# Test the exported products of cuBLAS against Arb balls (FLINT through Arblib). Version 4 of the checker, for bundles of
# format 3, see FORMAT.md. The design is ARB_DESIGN.md, the rules Z, B and Q with their proofs are in FASTER.md, section 3;
# new in version 4 are the rules C, D and L, with their proofs in RULES_v4.md. These files, and CHECKED_DESIGN.md named
# below, are working notes that are not part of this repository; README.md says what the rules are.
#
#   julia -t 1 --project=cert/NSCert.jl cublas_arb.jl selftest PART[,PART...]      PART: all, or a name of the list
#                                                      that "selftest list" prints. "sample=FOLDER" reads a folder
#                                                      with good, bad and split written by the exporter's test.
#   julia -t 1 --project=cert/NSCert.jl cublas_arb.jl check OUT [--job NAME] [--idle-minutes M] [--reclaim NAMES]
#                                        [--keep] [--method auto|cut|dot|long|mat] [--product whole|arb]
#                                        [--columns C] [--inner I] [--rows R] [--balls B]
#   julia -t 1 --project=cert/NSCert.jl cublas_arb.jl summary OUT --expect cell_models=91,holds=6,bounds_second_model=11
#
# check: takes each complete bundle of OUT/queue, refuses it if its head.txt is not exactly of format 3, verifies the
#        SHA-256 of every array, tests every number of every call, writes OUT/results/<bundle>.txt (synced to disk),
#        and only then deletes the bundle if all passed (--keep: keeps it). A bundle with a failed number is moved to
#        OUT/failed. An error (a wrong head, memory, disk, a damaged file) is no result: the bundle stays in OUT/queue
#        and OUT/errors/<bundle>.txt says why. Many processes may run on one OUT, each with its own --job NAME.
#        --reclaim NAME1,NAME2: also take the bundles claimed by these jobs, which the user knows to be dead.
#        Exit 0: at least one bundle tested, all passed, none left claimed by others. 1: a number failed or an error.
#        2: wrong use. 3: nothing wrong seen, but no bundle was tested or some are claimed by others without a result.
#        One process uses one thread. There is no sampling: every number is tested, or the bundle has no PASS.
#        Memory: the columns of every line are cut, so no call has its balls made at once. Measured on one machine with
#        blocks as large as --balls allows and S for every number: 0.9 GB. The pages of data.bin that a process has
#        mapped are shown on top of that, but in /dev/shm they are the pages of the queue, not a second copy.
# summary: one line for each line of the program; the last line says PASSED only if every expected unit has ONE clean
#        piece (one execution) whose calls are all in passed bundles, and no bundle of OUT failed or is unchecked.
#
# The inequality for each number (one part of one entry; x_k y_k its J real products; S the sum of their moduli):
#     20 * 2^53 * |C - sum x_k y_k|  <  (20 J + 1) * S  [+ 20 J * 2^-1022 on the lines with an allowance]
# which is |C - sum| < (J + 1/20) 2^-53 S [+ J 2^-1075]. Strict: equality and a ball that reaches the bound fail.
# S = 0: C must be 0. All doubles enter Arb exactly (arb_set_d). J is the J of the CALL (FORMAT.md), also when places
# with zeros are left out. The steps for one number:
#   1. T = a ball that contains C - sum: by arb_dot ("dot") or by arb_mat_mul_block ("mat"), 128 bits; or from the factors
#      cut to whole numbers of at most 61 bits ("cut") or 125 bits ("long"), their product, and a radius for what was cut
#      off (rules C and D; there C, sum and S are all taken times one power of 2, which changes nothing below).
#   2. T is exactly 0: passed ("equal").                                                                 (rule Q, 1)
#   3. t >= |T|, c <= |C|, and (20*2^53 + 20J + 1) t < (20J + 1) c: passed ("quick"), because S >= c - t. (rule Q, 2)
#      "cut" and "long", if this leaves many numbers: l <= S from factors cut to 27 bits, 20*2^53 t < (20J + 1) l: passed
#      ("sums", rule L). What is still left over begins again at step 1 with "dot", one number at a time.
#   4. S as a ball, 128 bits; the inequality with arb_lt ("certainly less"): passed ("sums").
#   5. Otherwise T, S and both sides again at 4400 bits from the doubles, where no operation rounds (products of
#      doubles lie between 2^-2148 and 2^2048): this verdict is that of exact arithmetic.
# Every step is a proof, so the way that is taken (chosen by the time it takes) cannot change a verdict. A
# finite number fails only at step 5.

module CublasArb

# One thread for every BLAS that FLINT may call. Set here, before Arblib loads it: a wrapper that starts Julia may
# drop variables of the environment. With at most 250 rows in a block FLINT 3.4 calls no BLAS, except for factors
# whose numbers have together fewer than 54 bits (then the sums are whole numbers below 2^53, which doubles hold exactly).
# The cut factors of version 4 have at least 27 bits each, also in rule L (L_BITS; RULES_v4.md, section 8).
ENV["OPENBLAS_NUM_THREADS"] = "1"
ENV["OMP_NUM_THREADS"] = "1"

using Arblib, SHA, Printf, Random, Mmap, Libdl

const lib = Arblib.libflint
const ArbS = Arblib.arb_struct
const P = Ptr{ArbS}
const MatS = Arblib.arb_mat_struct
const VecS = Arblib.arb_vec_struct
const MagP = Ptr{Arblib.mag_struct}
const BALL = 48                       # sizeof(arb_struct); the self-test and check_dir ask it
const PREC = 128
const HIGH = 4400
const FORMAT = "nsbn-cublas-3"

# ------------------------------------------------------------------------------------------------ FLINT, by ccall
# Every name below is in the source of Arblib 1.7.0 (src/arbcalls/arb.jl, arb_mat.jl, mag.jl; src/arb_types.jl).
set_d!(z::P, x::Float64) = ccall((:arb_set_d, lib), Cvoid, (P, Cdouble), z, x)
set_ui!(z::P, x::Integer) = ccall((:arb_set_ui, lib), Cvoid, (P, Culong), z, x)
zero!(z::P) = ccall((:arb_zero, lib), Cvoid, (P,), z)
abs!(z::P, x::P) = ccall((:arb_abs, lib), Cvoid, (P, P), z, x)
add!(z::P, x::P, y::P, prec) = ccall((:arb_add, lib), Cvoid, (P, P, P, Int), z, x, y, prec)
addmul!(z::P, x::P, y::P, prec) = ccall((:arb_addmul, lib), Cvoid, (P, P, P, Int), z, x, y, prec)
mul_ui!(z::P, x::P, n::Integer, prec) = ccall((:arb_mul_ui, lib), Cvoid, (P, P, Culong, Int), z, x, n, prec)
mul_2exp!(z::P, x::P, e::Int) = ccall((:arb_mul_2exp_si, lib), Cvoid, (P, P, Int), z, x, e)
lt(x::P, y::P) = ccall((:arb_lt, lib), Cint, (P, P), x, y) != 0
le(x::P, y::P) = ccall((:arb_le, lib), Cint, (P, P), x, y) != 0
iszero_(x::P) = ccall((:arb_is_zero, lib), Cint, (P,), x) != 0
ispos(x::P) = ccall((:arb_is_positive, lib), Cint, (P,), x) != 0
# res = initial + (-1)^subtract * sum x[k*xstep] y[k*ystep]; initial may be res itself
dot!(res::P, initial::P, subtract::Bool, x::P, y::P, len::Int, prec) =
    ccall((:arb_dot, lib), Cvoid, (P, P, Cint, P, Int, P, Int, Int, Int), res, initial, subtract, x, 1, y, 1, len, prec)
matmul!(C::MatS, A::MatS, B::MatS) =
    ccall((:arb_mat_mul_block, lib), Cvoid, (Ref{MatS}, Ref{MatS}, Ref{MatS}, Int), C, A, B, PREC)
matsub!(C::MatS, A::MatS, B::MatS) =
    ccall((:arb_mat_sub, lib), Cvoid, (Ref{MatS}, Ref{MatS}, Ref{MatS}, Int), C, A, B, PREC)
matadd!(C::MatS, A::MatS, B::MatS) =
    ccall((:arb_mat_add, lib), Cvoid, (Ref{MatS}, Ref{MatS}, Ref{MatS}, Int), C, A, B, PREC)
# bounds with 30 bits and their direction
get_mag!(z::MagP, x::P) = ccall((:arb_get_mag, lib), Cvoid, (MagP, P), z, x)                            # z >= |x|
mag_lower!(z::MagP, x::Float64) = ccall((:mag_set_d_lower, lib), Cvoid, (MagP, Cdouble), z, x)          # z <= |x|
mag_mul_lower!(z::MagP, x::MagP, y::MagP) = ccall((:mag_mul_lower, lib), Cvoid, (MagP, MagP, MagP), z, x, y)
mag_less(x::MagP, y::MagP) = ccall((:mag_cmp, lib), Cint, (MagP, MagP), x, y) < 0
add_error!(z::P, e::MagP) = ccall((:arb_add_error_mag, lib), Cvoid, (P, MagP), z, e)                    # radius + e

# whole numbers of any size (fmpz) and matrices of them, for the ways "cut" and "long"
const Z = Ptr{Int}                                                                                      # one fmpz
mutable struct WholeMat                                          # fmpz_mat_struct, src/fmpz_types.h of FLINT 3.4.0
    entries::Z
    r::Int
    c::Int
    stride::Int
    function WholeMat(r::Int, c::Int)                            # all entries 0
        m = new(C_NULL, 0, 0, 0)
        ccall((:fmpz_mat_init, lib), Cvoid, (Ref{WholeMat}, Int, Int), m, r, c)
        return finalizer(x -> ccall((:fmpz_mat_clear, lib), Cvoid, (Ref{WholeMat},), x), m)
    end
end
const AnyMat = Union{MatS,WholeMat}
# z = a 2^s and T = T - q, both exact but for the rounding to 128 bits, which goes into the radius of T
function set_whole!(z::Z, a::Int, s::Int)
    ccall((:fmpz_set_si, lib), Cvoid, (Z, Int), z, a)
    s > 0 && ccall((:fmpz_mul_2exp, lib), Cvoid, (Z, Z, Culong), z, z, s)
    return nothing
end
function set_whole!(z::P, a::Int, s::Int)
    ccall((:arb_set_si, lib), Cvoid, (P, Int), z, a)
    s > 0 && mul_2exp!(z, z, s)
    return nothing
end
subtract!(T::P, q::Z) = ccall((:arb_sub_fmpz, lib), Cvoid, (P, P, Z, Int), T, T, q, PREC)
subtract!(T::P, q::P) = ccall((:arb_sub, lib), Cvoid, (P, P, P, Int), T, T, q, PREC)
least!(z::MagP, q::Z) = ccall((:mag_set_fmpz_lower, lib), Cvoid, (MagP, Z), z, q)                       # z <= |q|
least!(z::MagP, q::P) = ccall((:arb_get_mag_lower, lib), Cvoid, (MagP, P), z, q)                        # z <= |q|
matmul!(C::WholeMat, A::WholeMat, B::WholeMat) =                 # exact
    ccall((:fmpz_mat_mul, lib), Cvoid, (Ref{WholeMat}, Ref{WholeMat}, Ref{WholeMat}), C, A, B)

@inline at(v::VecS, i::Int) = (1 <= i <= v.n || throw(BoundsError()); v.entries + (i - 1) * BALL)
"Entry (r, c) of a matrix of balls, both from 1."
@inline function entry(m::MatS, r::Int, c::Int)
    1 <= r <= m.r && 1 <= c <= m.c || throw(BoundsError())
    return m.entries + ((r - 1) * m.stride + (c - 1)) * BALL
end
@inline function entry(m::WholeMat, r::Int, c::Int)
    1 <= r <= m.r && 1 <= c <= m.c || throw(BoundsError())
    return m.entries + ((r - 1) * m.stride + (c - 1)) * 8
end

# ------------------------------------------------------------------------------------------- the table of lines
# (stage, file, first line, last line, allowance, largest J of the page for real / complex factors; 0: no count)
const TABLE = [
    ("bounds_second_model", "bounds/cell_polynomials.py", 337, 337, "loss", 100, 100),
    ("bounds_second_model", "bounds/second_model_suprema.py", 349, 349, "none", 100, 100),
    ("bounds_second_model", "bounds/second_model_suprema.py", 350, 350, "none", 100, 100),
    ("bounds_second_model", "bounds/second_model_suprema.py", 366, 366, "none", 2500, 5000),
    ("bounds_second_model", "bounds/second_model_suprema.py", 496, 496, "none", 2400, 2400),
    ("bounds_second_model", "bounds/second_model_suprema.py", 500, 500, "none", 10, 10),
    ("holds", "holds/enclosures.py", 58, 58, "none", 49, 49),
    ("holds", "holds/enclosures.py", 304, 305, "type", 49, 98),
    ("holds", "holds/enclosures.py", 330, 331, "type", 49, 98),
    ("holds", "holds/enclosures.py", 332, 332, "none", 49, 49),
    ("holds", "holds/enclosures.py", 496, 496, "none", 2401, 2401),
    ("holds", "holds/enclosures.py", 509, 509, "none", 2401, 2401),
    ("holds", "holds/enclosures.py", 692, 692, "loss", 169, 169),
    ("holds", "holds/enclosures.py", 709, 711, "loss", 2401, 2401),
    ("holds", "holds/enclosures.py", 741, 741, "loss", 432000, 432000),
    ("cell_models", "models/cell_models.py", 223, 223, "loss", 2500, 2500),
    ("cell_models", "models/cell_models.py", 229, 229, "loss", 4, 4),
    ("cell_models", "models/cell_models.py", 231, 231, "loss", 4, 4),
    ("cell_models", "models/cell_models.py", 362, 362, "report", 0, 0),
    ("cell_models", "models/cell_models.py", 488, 488, "none", 2500, 2500),
    ("cell_models", "models/cell_models.py", 514, 514, "none", 10201, 10201),
    ("cell_models", "models/cell_models.py", 573, 573, "loss", 10201, 10201),
    ("cell_models", "models/cell_models.py", 723, 723, "none", 1200, 1200),
    ("cell_models", "models/cell_models.py", 724, 724, "none", 1200, 1200),
    ("cell_models", "models/cell_models.py", 729, 729, "none", 1200, 1200),
]

function rowof(stage, place)
    k = findlast(':', place)
    k === nothing && return nothing
    file, number = place[1:k-1], tryparse(Int, place[k+1:end])
    number === nothing && return nothing
    for row in TABLE
        row[1] == stage && row[2] == file && row[3] <= number <= row[4] && return row
    end
    return nothing
end

# --------------------------------------------------------------------------------------------------- the counts
mutable struct Tally
    numbers::Int      # parts of entries in the call
    equal::Int        # passed: C is the exact sum
    quick::Int        # passed by rule Q, S was not formed
    sums::Int         # passed with S
    again::Int        # of the passed ones: decided only at 4400 bits
    accepted::Int     # not finite, and allowed
    failed::Int
    untested::Int     # not settled
    why::Vector{String}
end
Tally() = Tally(0, 0, 0, 0, 0, 0, 0, 0, String[])
passed(t::Tally) = t.equal + t.quick + t.sums
judged(t::Tally) = passed(t) + t.accepted + t.failed + t.untested

# codes of one number
const FAIL, UNTESTED, EQUAL, QUICK, SUMS, ACCEPT = Int8(0), Int8(1), Int8(2), Int8(3), Int8(4), Int8(5)
good(code) = code in (EQUAL, QUICK, SUMS)

# --------------------------------------------------------------------------------------------- cutting (rule B)
"How a call is cut: at most so many columns, places of the inner index, rows of a block, and balls of one factor."
struct Cut
    columns::Int
    inner::Int
    rows::Int
    balls::Int
    product::Symbol          # "cut" and "long": :whole, fmpz_mat_mul; :arb, arb_mat_mul_block (RULES_v4.md, section 6)
end
const PRODUCT = :arb         # :whole is faster at short sums; not switched on (RULES_v4.md, section 6)
const CUT = Cut(2048, 16384, 250, 2^21, PRODUCT)
const L_BITS = 27                      # of the factors in rule L; with 20 FLINT multiplied them by a BLAS, in doubles
const CHUNK = 4096                     # places at a time when a single number is formed from the doubles

"1:n in ranges of at most `most`, nearly equal, one after the other. That nothing is left out or taken twice is asked."
function pieces(n::Int, most::Int)
    n >= 1 && most >= 1 || error("cutting: $n into pieces of $most")
    step = cld(n, cld(n, most))
    list = [a:min(n, a + step - 1) for a in 1:step:n]
    next = 1
    for r in list
        first(r) == next && 1 <= length(r) <= most || error("cutting: wrong ranges")
        next = last(r) + 1
    end
    next == n + 1 || error("cutting: wrong ranges")
    return list
end

# ---------------------------------------------------------------------------------------------- one part of one pair
"""One part (real or imaginary) of one pair, read in place from the doubles D of data.bin:
X (M rows, len places), Y (len places, N columns), C (M, N). J is the J of the CALL and enters the bound; len counts
the places that are used (zero places are left out, rule Z)."""
struct Part
    D::Vector{Float64}
    M::Int
    N::Int
    J::Int
    len::Int
    a0::Int                    # X[i,t] = +-D[a0 + (i-1) astep + xo[t]]
    astep::Int
    xo::Vector{Int}
    minus::Vector{Bool}
    b0::Int                    # Y[t,j] = D[b0 + yo[t] + (j-1) step]
    yo::Vector{Int}
    c0::Int                    # C[i,j] = D[c0 + ((i-1) N + (j-1)) step]
    step::Int                  # 1 real, 2 complex
    bad::Bool                  # a number of a factor is not finite: then no place is left out
    rowbad::Vector{Bool}       # (empty if not bad)
    colbad::Vector{Bool}
    pair::Int
    part::Int
    serial::Int                # a number of its own for every Part of the process
end

@inline function xval(p::Part, i::Int, t::Int)
    v = p.D[p.a0+(i-1)*p.astep+p.xo[t]]
    return p.minus[t] ? -v : v
end
@inline yval(p::Part, t::Int, j::Int) = p.D[p.b0+p.yo[t]+(j-1)*p.step]
@inline cplace(p::Part, i::Int, j::Int) = p.c0 + ((i - 1) * p.N + (j - 1)) * p.step
@inline isbad(p::Part, i::Int, j::Int) = p.bad && (p.rowbad[i] || p.colbad[j])

"For the factor A of a pair (rows of `width` doubles): nz[q], is there a number not 0 in column q? Returns: all finite?"
function scan_rows!(nz::Vector{Bool}, D::Vector{Float64}, first::Int, rows::Int, width::Int)
    length(nz) == width || error("scan")
    checkbounds(D, first:first+rows*width-1)
    infinite = false
    for i in 0:rows-1
        o = first + i * width - 1
        @inbounds @simd for q in 1:width
            v = D[o+q]
            nz[q] |= v != 0
            infinite |= !isfinite(v)
        end
    end
    return !infinite
end

"For the factor B of a pair (one row of N numbers, each of w doubles, for each place): as scan_rows!."
function scan_places!(nz::Vector{Bool}, D::Vector{Float64}, first::Int, places::Int, N::Int, w::Int)
    length(nz) == places * w || error("scan")
    checkbounds(D, first:first+places*N*w-1)
    infinite = false
    for k in 0:places-1, c in 0:w-1
        o = first + k * N * w + c
        some = false
        @inbounds @simd for j in 0:N-1
            v = D[o+j*w]
            some |= v != 0
            infinite |= !isfinite(v)
        end
        nz[k*w+c+1] = some
    end
    return !infinite
end

# ---------------------------------------------------------------------------------------------------- work space
const WAYS = (:cut, :dot, :long, :mat)                           # in this order they are tried
"Nanoseconds for one product, as measured for each way; age: numbers judged since that way was timed."
struct Rate
    ns::Vector{Float64}
    age::Vector{Int}
end
Rate() = Rate(fill(NaN, 4), zeros(Int, 4))

const XX, YY, YM, TT, SS, QQ, XW, YW, QW, XL, YL, QL = 1:12        # slots of matrices (YM: moduli of Y; from XW: whole numbers)
const YKey = Tuple{Int,Int,Int,Int,Int,Bool}
const NO_Y = (0, 0, 0, 0, 0, false)
# scalars in the work vector
const sT, sS, sD, sL, sR, sA, sBIG, sP, sN, sU, sV = 1:11

mutable struct Work
    cut::Cut
    mats::Vector{Union{Nothing,MatS,WholeMat}}
    sc::VecS
    xs::VecS
    ys::VecS
    mags::Vector{Int}                                            # five mag_struct of 16 bytes, all bits 0 = the number 0
    yhave::Vector{YKey}                                          # what stands in the slots YY and YM
    serial::Int
    rest::Vector{Tuple{Int,Int}}
    rates::Dict{NTuple{4,Int},Rate}
    aside::UInt64                                                # nanoseconds spent on the balls of Y
    words::Vector{Int}                                           # the two halves of a whole number of 128 bits
    by::Vector{Int}                                              # numbers judged by each of the WAYS
end
Work(cut::Cut = CUT) = Work(cut, Union{Nothing,MatS,WholeMat}[nothing for _ in 1:12], VecS(11), VecS(CHUNK), VecS(CHUNK),
                            zeros(Int, 10), YKey[NO_Y, NO_Y], 0, Tuple{Int,Int}[], Dict{NTuple{4,Int},Rate}(), UInt64(0), zeros(Int, 2), zeros(Int, 4))

"The matrix of balls in a slot, with exactly r rows and c columns. FLINT's memory is freed at once, not by Julia."
function mat!(w::Work, slot::Int, r::Int, c::Int, ::Type{M} = MatS)::M where {M<:AnyMat}
    m = w.mats[slot]
    if m isa M
        m.r == r && m.c == c && return m
        w.mats[slot] = nothing
        slot in (YY, YM) && (w.yhave[slot-YY+1] = NO_Y)
        finalize(m)
    end
    m = M(r, c)
    w.mats[slot] = m
    return m
end

function free!(w::Work)
    for slot in eachindex(w.mats)
        m = w.mats[slot]
        w.mats[slot] = nothing
        m === nothing || finalize(m)
    end
    fill!(w.yhave, NO_Y)
end

"Balls of X[rows, inner], or of the moduli."
function fill_x!(w::Work, p::Part, rows, inner, moduli::Bool)
    m = mat!(w, XX, length(rows), length(inner))
    for (r, i) in enumerate(rows), (q, t) in enumerate(inner)
        v = xval(p, i, t)
        isfinite(v) || (v = 0.0)                                 # such rows are judged by nonfinite()
        set_d!(entry(m, r, q), moduli ? abs(v) : v)
    end
    return m
end

"Balls of Y[inner, cols], or of the moduli; turned: one row of the matrix is one column of Y (for arb_dot). They are
kept for the next block of rows, balls and moduli apart; the key names the Part and the ranges, so nothing old is
ever used."
function fill_y!(w::Work, p::Part, inner, cols, turned::Bool, moduli::Bool)
    slot = moduli ? YM : YY
    have = slot - YY + 1
    key = (p.serial, first(inner), last(inner), first(cols), last(cols), turned)
    r, c = turned ? (length(cols), length(inner)) : (length(inner), length(cols))
    m = mat!(w, slot, r, c)
    w.yhave[have] == key && return m
    started = time_ns()
    w.yhave[have] = NO_Y
    if turned
        for (s, j) in enumerate(cols), (q, t) in enumerate(inner)
            v = yval(p, t, j)
            isfinite(v) || (v = 0.0)
            set_d!(entry(m, s, q), moduli ? abs(v) : v)
        end
    else
        for (q, t) in enumerate(inner), (s, j) in enumerate(cols)
            v = yval(p, t, j)
            isfinite(v) || (v = 0.0)
            set_d!(entry(m, q, s), moduli ? abs(v) : v)
        end
    end
    w.yhave[have] = key
    w.aside += time_ns() - started
    return m
end

# --------------------------------------------------------------------------------------------------- the kernel
"Balls for all numbers of a block. moduli = false: slot TT, C - sum. moduli = true: slot SS, the sum S of the moduli.
Every way gives a ball that contains the exact value; a sum of balls contains the sum."
function balls!(w::Work, p::Part, rows, cols, way::Symbol, moduli::Bool)
    h, n = length(rows), length(cols)
    R = mat!(w, moduli ? SS : TT, h, n)
    for (r, i) in enumerate(rows), (s, j) in enumerate(cols)
        if moduli
            zero!(entry(R, r, s))
        else
            c = p.D[cplace(p, i, j)]
            set_d!(entry(R, r, s), isfinite(c) ? c : 0.0)
        end
    end
    for inner in pieces(p.len, w.cut.inner)
        L = length(inner)
        X = fill_x!(w, p, rows, inner, moduli)
        if way == :mat
            Y = fill_y!(w, p, inner, cols, false, moduli)
            Q = mat!(w, QQ, h, n)
            matmul!(Q, X, Y)
            moduli ? matadd!(R, R, Q) : matsub!(R, R, Q)
        else
            Y = fill_y!(w, p, inner, cols, true, moduli)
            for r in 1:h, s in 1:n
                e = entry(R, r, s)
                dot!(e, e, !moduli, entry(X, r, 1), entry(Y, s, 1), L, PREC)
            end
        end
    end
    return R
end

"One number from the doubles: T = C - sum (if with_t) and S (if with_s), as balls of `prec` bits in sc[sT], sc[sS]."
function single!(w::Work, p::Part, i, j, c, with_t::Bool, with_s::Bool, prec)
    S, T = at(w.sc, sS), at(w.sc, sT)
    with_s && zero!(S)
    with_t && set_d!(T, c)
    for inner in pieces(p.len, CHUNK)
        L = length(inner)
        for (q, t) in enumerate(inner)
            set_d!(at(w.xs, q), xval(p, i, t))
            set_d!(at(w.ys, q), yval(p, t, j))
        end
        with_t && dot!(T, T, true, at(w.xs, 1), at(w.ys, 1), L, prec)
        with_s || continue
        for q in 1:L
            abs!(at(w.xs, q), at(w.xs, q))
            abs!(at(w.ys, q), at(w.ys, q))
        end
        dot!(S, S, false, at(w.xs, 1), at(w.ys, 1), L, prec)
    end
end

"The constants of the rules Q and L for the J of a call: mags[5:6] = rho <= (20J + 1) / (20*2^53 + 20J + 1) and
mags[9:10] = sigma <= (20J + 1) / (20*2^53)."
function set_bounds!(w::Work, J::Int)
    GC.@preserve w for (place, below) in ((5, (UInt(20) << 53) + UInt(20J + 1)), (9, UInt(20) << 53))
        z, d = MagP(pointer(w.mags, place)), MagP(pointer(w.mags, 3))
        ccall((:mag_set_ui_lower, lib), Cvoid, (MagP, Culong), z, 20J + 1)
        ccall((:mag_set_ui, lib), Cvoid, (MagP, Culong), d, below)                    # >= below
        ccall((:mag_div_lower, lib), Cvoid, (MagP, MagP, MagP), z, z, d)
    end
    return nothing
end

"Rule Q, step 2. T contains C - sum (or both times one power of 2). true: the number is within the bound, whatever S is."
@inline function quick(w::Work, T::P, c::Float64)
    GC.@preserve w begin
        t, l, rho = MagP(pointer(w.mags)), MagP(pointer(w.mags, 3)), MagP(pointer(w.mags, 5))
        get_mag!(t, T)                                           # t >= |C - sum|
        mag_lower!(l, c)                                         # l <= |C|
        mag_mul_lower!(l, l, rho)
        return mag_less(t, l)
    end
end

"Rule L. T contains (C - sum) 2^-v, and q 2^shift <= S 2^-v. true: |C - sum| < (20J + 1) / (20*2^53) S."
@inline function below(w::Work, T::P, q, shift::Int)
    GC.@preserve w begin
        t, l, sigma = MagP(pointer(w.mags)), MagP(pointer(w.mags, 3)), MagP(pointer(w.mags, 9))
        get_mag!(t, T)
        least!(l, q)                                             # l <= q, q >= 0
        ccall((:mag_mul_2exp_si, lib), Cvoid, (MagP, MagP, Int), l, l, shift)
        mag_mul_lower!(l, l, sigma)
        return mag_less(t, l)
    end
end

"The inequality itself, T a ball for C - sum, S a ball for the sum of the moduli. FAIL: not certainly true."
function inequality(w::Work, T::P, S::P, c::Float64, J::Int, lossy::Bool, prec)::Int8
    iszero_(S) && return c == 0 ? SUMS : FAIL
    ispos(S) || return UNTESTED
    D, L, R, A = at(w.sc, sD), at(w.sc, sL), at(w.sc, sR), at(w.sc, sA)
    abs!(D, T)
    mul_ui!(L, D, 20, prec); mul_2exp!(L, L, 53)
    mul_ui!(R, S, 20J + 1, prec)
    if lossy
        set_ui!(A, 20J); mul_2exp!(A, A, -1022)
        add!(R, R, A, prec)
    end
    return lt(L, R) ? SUMS : FAIL
end

"C is not finite, or a factor of the entry is not. May C be what it is? See ARB_DESIGN.md, section 2."
function nonfinite(w::Work, p::Part, i, j, c::Float64)::Int8
    isfinite(c) && return FAIL                              # a finite result needs finite factors
    # A complex product may turn an infinite part of a factor into NaN (a multiplication by 1+0i does). (B) of
    # CHECKED_DESIGN.md allows NaN where a factor of the row or column is not finite.
    p.step == 2 && isnan(c) && isbad(p, i, j) && return ACCEPT
    sc = w.sc
    hasnan = pinf = ninf = false
    zero!(at(sc, sP)); zero!(at(sc, sN))
    for t in 1:p.len
        x, y = xval(p, i, t), yval(p, t, j)
        if isnan(x) || isnan(y) || (isinf(x) && y == 0) || (isinf(y) && x == 0)
            hasnan = true
        elseif isinf(x) || isinf(y)
            signbit(x) == signbit(y) ? (pinf = true) : (ninf = true)
        elseif x != 0 && y != 0
            set_d!(at(sc, sU), abs(x)); set_d!(at(sc, sV), abs(y))
            addmul!(at(sc, signbit(x) == signbit(y) ? sP : sN), at(sc, sU), at(sc, sV), HIGH)
        end
    end
    set_ui!(at(sc, sBIG), 1); mul_2exp!(at(sc, sBIG), at(sc, sBIG), 1022)
    up = pinf || le(at(sc, sBIG), at(sc, sP))               # the positive products can reach +Inf
    down = ninf || le(at(sc, sBIG), at(sc, sN))
    ok = if isnan(c)
        hasnan || (up && down)
    elseif c > 0
        !hasnan && !ninf && up
    else
        !hasnan && !pinf && down
    end
    return ok ? ACCEPT : FAIL
end

function note!(tally::Tally, code::Int8, p::Part, i, j, record)
    if code == EQUAL
        tally.equal += 1
    elseif code == QUICK
        tally.quick += 1
    elseif code == SUMS
        tally.sums += 1
    elseif code == ACCEPT
        tally.accepted += 1
    else
        code == FAIL ? (tally.failed += 1) : (tally.untested += 1)
        length(tally.why) < 5 &&
            push!(tally.why, @sprintf("pair %d part %d row %d column %d J=%d places=%d C=%.17g %s", p.pair, p.part, i, j,
                                      p.J, p.len, p.D[cplace(p, i, j)], code == FAIL ? "FAILS" : "not settled"))
    end
    if record !== nothing
        q = cplace(p, i, j) - record.first + 1
        record.codes[q] == Int8(-1) || error("a number was judged twice")
        record.codes[q] = code
    end
    return nothing
end

"The verdict of every number of a block: each number of rows x cols gets exactly one code."
function judge!(w::Work, p::Part, rows, cols, way::Symbol, lossy::Bool, tally::Tally, record)
    T = balls!(w, p, rows, cols, way, false)
    empty!(w.rest)
    for (r, i) in enumerate(rows), (s, j) in enumerate(cols)
        c = p.D[cplace(p, i, j)]
        if !isfinite(c) || isbad(p, i, j)
            note!(tally, nonfinite(w, p, i, j, c), p, i, j, record)
        elseif iszero_(entry(T, r, s))
            note!(tally, EQUAL, p, i, j, record)
        elseif quick(w, entry(T, r, s), c)
            note!(tally, QUICK, p, i, j, record)
        else
            push!(w.rest, (r, s))
        end
    end
    isempty(w.rest) && return nothing
    # many numbers need S: it is formed for the whole block, in the same way; else for each of them from the doubles
    whole = (way == :mat ? 8 : 4) * length(w.rest) > length(rows) * length(cols)
    S = whole ? balls!(w, p, rows, cols, way, true) : T            # (T: not used)
    for (r, s) in w.rest
        i, j = rows[r], cols[s]
        c = p.D[cplace(p, i, j)]
        whole || single!(w, p, i, j, c, false, true, PREC)
        code = with_sums(w, p, i, j, c, entry(T, r, s), whole ? entry(S, r, s) : at(w.sc, sS), lossy, tally)
        note!(tally, code, p, i, j, record)
    end
    return nothing
end

"Steps 4 and 5 for one number: the inequality with the balls T and S of 128 bits, then, if needed, all again at 4400."
function with_sums(w::Work, p::Part, i, j, c, T::P, S::P, lossy::Bool, tally::Tally)::Int8
    code = inequality(w, T, S, c, p.J, lossy, PREC)
    code == SUMS && return SUMS
    single!(w, p, i, j, c, true, true, HIGH)
    code = inequality(w, at(w.sc, sT), at(w.sc, sS), c, p.J, lossy, HIGH)
    tally.again += code == SUMS
    return code
end

# ------------------------------------------------------------ whole numbers: the ways "cut" and "long" (RULES_v4.md)
# |v| = mantissa(v) * 2^(field(v) - 1075) for every finite double, and |v| < 2^(field(v) - 1022).
@inline field(v::Float64) = max(Int((reinterpret(UInt64, v) >> 52) & 0x7ff), 1)
@inline function mantissa(v::Float64)
    bits = reinterpret(UInt64, v)
    return Int(bits & 0x000fffffffffffff) | ((bits >> 52) & 0x7ff == 0 ? 0 : 1 << 52)
end
two_to(e::Int) = reinterpret(Float64, UInt64(e + 1023) << 52)    # 2^e, for -1022 <= e <= 1023

"One factor cut to whole numbers, line by line (a line: a row of X, a column of Y; k: the place)."
struct Lines
    unit::Vector{Int}        # q: the entry v stands in the matrix as a = v 2^-q, cut off toward 0
    size::Vector{Int}        # sum of (|a| + 1) over the places whose v is not 0 <= size * 2^grain(bits)
    lost::Vector{Bool}       # was anything cut off in this line?
end

grain(bits::Int) = max(bits - 41, 0)

"Rule C. m[line, k] (turned: m[k, line]) = val(line, k) 2^-q as a whole number, |.| < 2^bits, cut off toward 0."
function cut!(m::AnyMat, turned::Bool, val::F, lines::Int, places::Int, bits::Int) where {F}
    f = Lines(zeros(Int, lines), zeros(Int, lines), zeros(Bool, lines))
    for i in 1:lines
        top = 0                                                  # the largest field; 0: the line is 0
        for k in 1:places
            v = val(i, k)
            v == 0 || (top = max(top, field(v)))
        end
        q = top - 1022 - bits
        size, lost = 0, false
        for k in 1:places
            v = val(i, k)
            z = turned ? entry(m, k, i) : entry(m, i, k)
            if v == 0
                set_whole!(z, 0, 0)
                continue
            end
            n, s = mantissa(v), field(v) - 1075 - q              # |v| 2^-q = n 2^s < 2^bits
            if s < 0                                             # (a shift by 64 and more gives 0)
                a = n >> -s
                lost |= a << -s != n
                n, s = a, 0
            end
            size += (n >> (grain(bits) - s)) + 1                 # s > 0 only for bits > 53; then grain(bits) - s >= 12
            bits <= 61 && ((n, s) = (n << s, 0))
            set_whole!(z, signbit(v) ? -n : n, s)
        end
        f.unit[i], f.size[i], f.lost[i] = q, size, lost
    end
    return f
end

"Rule D for the matrix Q of any way: T contains (C - sum) 2^-u, where |sum 2^-u - q| <= e 2^grain(bits). Returns C 2^-u,
which is exact; NaN: C is too small or too large for that, the number is left over."
@inline function difference!(w::Work, q, c::Float64, u::Int, e::Int, bits::Int)
    g = c == 0 ? 0 : field(c) - 1075 - u                         # |C| 2^-u = mantissa 2^g
    -900 <= g <= 900 || return NaN
    v = copysign(mantissa(c) * two_to(g), c)
    T, r = at(w.sc, sT), MagP(pointer(w.mags, 7))
    set_d!(T, v)
    subtract!(T, q)
    if e > 0
        ccall((:mag_set_ui_2exp_si, lib), Cvoid, (MagP, Culong, Int), r, e, grain(bits))
        add_error!(T, r)
    end
    return v
end

"Rule D for bits <= 61, where |q| <= 2^126: C 2^-u - q is formed exactly in whole numbers of 128 bits. T contains
(C - sum) 2^-(u+32); returns C 2^-(u+32). e as above."
@inline function short!(w::Work, q::Z, c::Float64, u::Int, e::Int, bits::Int)
    g = c == 0 ? 0 : field(c) - 1075 - u
    0 <= g <= 73 || return NaN                                   # then C 2^-u is a whole number below 2^126
    n = Int128(mantissa(c)) << g
    words = pointer(w.words)
    ccall((:fmpz_get_signed_uiui, lib), Cvoid, (Z, Z, Z), words, words + 8, q)        # q = first 2^64 + second
    d = (signbit(c) ? -n : n) - ((Int128(w.words[1]) << 64) + reinterpret(UInt64, w.words[2]))
    T, r = at(w.sc, sT), MagP(pointer(w.mags, 7))
    high = d >> 32                                               # high 2^32 <= d < (high + 1) 2^32
    -(Int128(1) << 62) < high < Int128(1) << 62 || return NaN
    ccall((:arb_set_si, lib), Cvoid, (P, Int), T, high % Int)
    if d != 0 || e != 0
        ccall((:mag_set_ui_2exp_si, lib), Cvoid, (MagP, Culong, Int), r, (e >> (32 - grain(bits))) + 2, 0)
        add_error!(T, r)
    end
    return mantissa(c) * two_to(g - 32)
end

"The verdict of every number of a block, all factors finite: a ball for C - sum from the product of the cut factors, then
rule Q; if many are left over, a lower bound of S from factors cut to L_BITS (rule L). A number that is then still left
over goes the way of single numbers, from the doubles. M: WholeMat, or MatS for the product by arb_mat_mul_block."
function judge_whole!(w::Work, p::Part, rows, cols, way::Symbol, lossy::Bool, tally::Tally, record, ::Type{M}) where {M<:AnyMat}
    h, n, K = length(rows), length(cols), p.len
    bits = way == :long ? 125 : min(61, (126 - (64 - leading_zeros(K))) >> 1)         # cut: K 2^(2 bits) <= 2^126
    direct = way == :cut && M === WholeMat                       # then short!
    X, Y, Q = mat!(w, XW, h, K, M), mat!(w, YW, K, n, M), mat!(w, QW, h, n, M)
    x = cut!(X, false, (r, k) -> xval(p, rows[r], k), h, K, bits)
    y = cut!(Y, true, (s, k) -> yval(p, k, cols[s]), n, K, bits)
    matmul!(Q, X, Y)
    T = at(w.sc, sT)
    ball!(r, s, c) = begin                                       # T for one number, and C in the units of T
        u = x.unit[r] + y.unit[s]
        e = (x.lost[r] ? y.size[s] : 0) + (y.lost[s] ? x.size[r] : 0)                 # rule C
        direct ? short!(w, entry(Q, r, s), c, u, e, bits) : difference!(w, entry(Q, r, s), c, u, e, bits)
    end
    empty!(w.rest)
    for r in 1:h, s in 1:n
        i, j = rows[r], cols[s]
        c = p.D[cplace(p, i, j)]
        if !isfinite(c)
            note!(tally, nonfinite(w, p, i, j, c), p, i, j, record)
            continue
        end
        v = ball!(r, s, c)
        if isnan(v)
            push!(w.rest, (r, s))
        elseif iszero_(T)
            note!(tally, EQUAL, p, i, j, record)
        elseif quick(w, T, v)
            note!(tally, QUICK, p, i, j, record)
        else
            push!(w.rest, (r, s))
        end
    end
    if 16 * length(w.rest) > h * n                               # rule L
        X, Y, L = mat!(w, XL, h, K, M), mat!(w, YL, K, n, M), mat!(w, QL, h, n, M)
        a = cut!(X, false, (r, k) -> abs(xval(p, rows[r], k)), h, K, L_BITS)
        b = cut!(Y, true, (s, k) -> abs(yval(p, k, cols[s])), n, K, L_BITS)
        matmul!(L, X, Y)                                         # L[r, s] 2^(a.unit + b.unit) <= S
        filter!(w.rest) do (r, s)
            i, j = rows[r], cols[s]
            v = ball!(r, s, p.D[cplace(p, i, j)])
            shift = a.unit[r] + b.unit[s] - x.unit[r] - y.unit[s] - (direct ? 32 : 0)
            (isnan(v) || !below(w, T, entry(L, r, s), shift)) && return true
            note!(tally, SUMS, p, i, j, record)
            return false
        end
    end
    for (r, s) in w.rest
        i, j = rows[r], cols[s]
        c = p.D[cplace(p, i, j)]
        single!(w, p, i, j, c, true, false, PREC)
        code = iszero_(T) ? EQUAL : quick(w, T, c) ? QUICK : UNTESTED
        if code == UNTESTED
            single!(w, p, i, j, c, false, true, PREC)
            code = with_sums(w, p, i, j, c, T, at(w.sc, sS), lossy, tally)
        end
        note!(tally, code, p, i, j, record)
    end
    return nothing
end


"Which way for the next block. Every way is a proof, so this decides no verdict. With auto each way is tried twice on
blocks like this (the first time does not count, it also makes the matrices); then the fastest is taken, and the others
are timed again now and then, the slower the more seldom, but at the latest after 320 million numbers. Returns the way and the Rate that gets its time (or nothing)."
function which(w::Work, p::Part, n::Int, method::Symbol, tag::Int)
    fits(way) = way == :dot || (way == :mat ? p.len >= 12 && p.M >= 12 && n >= 12 :
                                !p.bad && p.len <= min(w.cut.inner, 2^20) && (method != :auto || n * min(p.M, w.cut.rows) >= 64))
    method == :auto || return (fits(method) || method == :mat ? method : :dot), nothing
    size_of(x) = 64 - leading_zeros(x)
    rate = get!(Rate, w.rates, (tag, size_of(p.len), size_of(n), size_of(min(p.M, w.cut.rows))))
    best = 0
    for (k, way) in enumerate(WAYS)
        fits(way) || continue
        rate.ns[k] < Inf || return way, rate                     # NaN: never tried; Inf: once
        (best == 0 || rate.ns[k] < rate.ns[best]) && (best = k)
    end
    for (k, way) in enumerate(WAYS)
        fits(way) && k != best && rate.age[k] > 20_000_000 * min((rate.ns[k] / rate.ns[best])^2, 16) && return way, rate
    end
    return WAYS[best], rate
end

"All numbers of one part. The columns are cut at every line, so the balls of B are never made for a whole call."
function check_part!(w::Work, p::Part, method::Symbol, tag::Int, lossy::Bool, tally::Tally, record)
    L = min(p.len, w.cut.inner)
    for cols in pieces(p.N, clamp(div(w.cut.balls, L), 1, w.cut.columns))
        n = length(cols)
        most_block = clamp(div(w.cut.balls, L), 1, w.cut.rows)
        # dots: a block that stays in the fast memory; more rows if the balls of B are made again for every inner piece
        most_dot = clamp(min(div(4096, n), div(p.len > L ? w.cut.balls : 32768, L)), 1, w.cut.rows)
        next = 1                                                 # the first row of these columns not judged yet
        while next <= p.M
            way, rate = which(w, p, n, method, tag)
            k = findfirst(==(way), WAYS)
            k === nothing && error("unknown method $way")
            most = way == :dot ? most_dot : most_block
            h = min(cld(p.M, cld(p.M, most)), p.M - next + 1)
            rows = next:next+h-1
            started = time_ns()
            w.aside = 0
            if way in (:cut, :long)
                judge_whole!(w, p, rows, cols, way, lossy, tally, record, w.cut.product == :whole ? WholeMat : MatS)
            else
                judge!(w, p, rows, cols, way, lossy, tally, record)
            end
            if rate !== nothing
                ns = Float64(time_ns() - started - w.aside) / (h * n * p.len)
                old = rate.ns[k]
                # one disturbed block shall not decide: a time can be too long, never too short, so a shorter one counts at once
                rate.ns[k] = isnan(old) ? Inf : isinf(old) ? ns : min(ns, 0.7old + 0.3ns)
                rate.age .+= h * n
                rate.age[k] = 0
            end
            w.by[k] += h * n
            next = last(rows) + 1
        end
    end
    return nothing
end

"""One call. D holds the doubles; a, b, c are the places in D of the first number of A (pairs, M, kept), B (pairs, kept,
N), C (pairs, M, N), row-major, complex numbers as (re, im). K is the inner size of the call that cuBLAS got; its J goes
into the bound. Returns the counts and the number of places used, added over pairs and parts.
record: nothing, or (first = c, codes = a vector of Int8, -1 for each double of C) for the self-test."""
function check_call(w::Work, D::Vector{Float64}, a::Int, b::Int, c::Int, cplx::Bool, pairs::Int, M::Int, K::Int,
                    kept::Int, N::Int, lossy::Bool; method::Symbol = :auto, tag::Int = 0, record = nothing)
    1 <= kept <= K && pairs >= 1 && M >= 1 && N >= 1 || error("a size of the call is wrong")
    s = cplx ? 2 : 1
    J = s * K
    J <= 2^40 || error("J is too large")
    checkbounds(D, a:a+pairs*M*kept*s-1)
    checkbounds(D, b:b+pairs*kept*N*s-1)
    checkbounds(D, c:c+pairs*M*N*s-1)
    tally, used = Tally(), 0
    fill!(w.yhave, NO_Y)
    set_bounds!(w, J)
    GC.@preserve w for pair in 0:pairs-1
        a0, b0 = a + pair * M * kept * s, b + pair * kept * N * s
        nza, nzb = zeros(Bool, kept * s), zeros(Bool, kept * s)
        finite = scan_rows!(nza, D, a0, M, kept * s) & scan_places!(nzb, D, b0, kept, N, s)
        finite || kept == K || error("head.txt leaves places out, but a number of A or B is not finite")
        rowbad = finite ? Bool[] : [any(q -> !isfinite(D[a0+(i-1)*kept*s+q]), 0:kept*s-1) for i in 1:M]
        colbad = finite ? Bool[] : [any(k -> any(q -> !isfinite(D[b0+(k*N+j-1)*s+q]), 0:s-1), 0:kept-1) for j in 1:N]
        for part in 1:s
            # the terms of one part: (which double of A, which of B, minus)
            terms = !cplx ? ((0, 0, false),) : part == 1 ? ((0, 0, false), (1, 1, true)) : ((0, 1, false), (1, 0, false))
            xo, yo, minus = Int[], Int[], Bool[]
            for (x, y, m) in terms, k in 0:kept-1
                # rule Z: all is finite, and one factor is 0 at this place in all rows, or in all columns
                finite && !(nza[k*s+x+1] && nzb[k*s+y+1]) && continue
                push!(xo, k * s + x); push!(yo, k * N * s + y); push!(minus, m)
            end
            if isempty(xo)                                       # all sums are 0: one place stays, so that C = 0 is asked
                push!(xo, 0); push!(yo, 0); push!(minus, false)
                x, y, _ = terms[1]
                xo[1], yo[1] = x, y
            end
            w.serial += 1
            p = Part(D, M, N, J, length(xo), a0, kept * s, xo, minus, b0, yo, c + pair * M * N * s + part - 1, s,
                     !finite, rowbad, colbad, pair + 1, part, w.serial)
            used += p.len
            check_part!(w, p, method, tag, lossy, tally, record)
        end
    end
    tally.numbers = pairs * M * N * s
    judged(tally) == tally.numbers || error("not every number was judged once: $(judged(tally)) of $(tally.numbers)")
    return tally, used
end

# ---------------------------------------------------------------------------------------------------- SHA-256
# The SHA-256 of OpenSSL (libcrypto of Julia's own folder) uses the instructions of the processor; that of the package
# SHA is several times slower. Before it is used, both must give the same on made-up data; else the package is used.
const FAST_SHA = Ref{Ptr{Cvoid}}(C_NULL)

function sha256_at(f::Ptr{Cvoid}, data::Ptr{UInt8}, bytes::Int)
    digest = zeros(UInt8, 32)
    r = ccall(f, Ptr{UInt8}, (Ptr{UInt8}, Csize_t, Ptr{UInt8}), data, bytes, digest)
    r == C_NULL && error("SHA256 of libcrypto failed")
    return bytes2hex(digest)
end

function find_fast_sha!()
    FAST_SHA[] = C_NULL
    for folder in (joinpath(Sys.BINDIR, "..", "lib", "julia"), joinpath(Sys.BINDIR, "..", "lib"))
        isdir(folder) || continue
        for name in sort(readdir(folder))
            startswith(name, "libcrypto.") || continue
            h = Libdl.dlopen(joinpath(folder, name); throw_error = false)
            h === nothing && continue
            f = Libdl.dlsym(h, :SHA256; throw_error = false)
            f === nothing && continue
            data = [UInt8((k * k + k >> 3) & 0xff) for k in 1:100_003]
            same = all((0, 1, 55, 56, 63, 64, 65, 4096, 100_003)) do n
                GC.@preserve data sha256_at(f, pointer(data), n) == bytes2hex(sha256(view(data, 1:n)))
            end
            same || continue
            FAST_SHA[] = f
            return true
        end
    end
    return false
end

"SHA-256 of the doubles D[r], as the bytes stand in memory (little-endian, as in data.bin)."
function sum_of_doubles(D::Vector{Float64}, r::UnitRange{Int})
    checkbounds(D, r)
    FAST_SHA[] == C_NULL && return bytes2hex(sha256(reinterpret(UInt8, D[r])))
    return GC.@preserve D sha256_at(FAST_SHA[], Ptr{UInt8}(pointer(D, first(r))), 8 * length(r))
end

# -------------------------------------------------------------------------------------------- head.txt (FORMAT.md)
struct Call
    line::String
    n::Int
    op::String
    cplx::Bool
    pairs::Int
    M::Int
    K::Int
    N::Int
    J::Int
    kept::Int
    arrays::NTuple{3,Int}         # numbers of the data lines of A, B, C
end

struct Head
    stage::String
    unit::String
    piece::String
    bundle::String
    bytes::Int
    calls::Vector{Call}
    offsets::Vector{Int}          # in bytes
    sizes::Vector{Int}            # in bytes
    sums::Vector{String}
end

"A whole number without sign and without leading zeros, from `least` on."
function whole(text, least::Int, what)
    occursin(r"\A(0|[1-9][0-9]{0,16})\z", text) || error("head.txt: $what is not a whole number: $(first(text, 40))")
    v = parse(Int, text)
    v >= least || error("head.txt: $what is $v, at least $least is wanted")
    return v
end

"The values of a line `name key=value key=value ...` with exactly these keys in this order."
function fields(line, name, keys)
    words = split(line, ' ')
    length(words) == length(keys) + 1 && words[1] == name || error("head.txt: a line is not as wanted: $(first(line, 80))")
    return map(zip(words[2:end], keys)) do (word, key)
        startswith(word, key * "=") && length(word) > length(key) + 1 ||
            error("head.txt: wanted $key= in the line $(first(line, 80))")
        String(word[length(key)+2:end])
    end
end

"""The list of the places kept is right: `all` if and only if kept = K; else ascending numbers and ranges from 0 to K-1,
as short as possible, none twice, together `kept` places."""
function check_places(text, kept::Int, K::Int)
    kept <= K || error("head.txt: K=$K is smaller than the number of places kept, $kept")
    if text == "all"
        kept == K || error("head.txt: places=all, but kept=$kept and K=$K")
        return nothing
    end
    kept < K || error("head.txt: all $K places are kept, but places is not `all`")
    count, last_ = 0, -2
    for part in split(text, ',')
        ends = split(part, '-')
        length(ends) <= 2 || error("head.txt: places: $(first(part, 40))")
        a = whole(ends[1], 0, "a place")
        b = length(ends) == 1 ? a : whole(ends[2], 0, "a place")
        length(ends) == 1 || a < b || error("head.txt: places: the range $a-$b")
        a > last_ + 1 || error("head.txt: places are not in order, twice, or not joined, at $a")
        b < K || error("head.txt: place $b does not exist, K=$K")
        count += b - a + 1
        last_ = b
    end
    count == kept || error("head.txt: the list has $count places, kept=$kept")
    return nothing
end

product(x...) = foldl(Base.Checked.checked_mul, x)

"Reads and checks all of head.txt that can be checked without the data. Throws at the first thing that is wrong."
function read_head(bytes::Vector{UInt8}, bundle::String)
    text = String(copy(bytes))
    isascii(text) || error("head.txt is not ASCII")
    endswith(text, '\n') || error("head.txt is cut off")
    all(c -> c == '\n' || ' ' <= c <= '~', text) || error("head.txt has other characters")
    lines = split(chop(text), '\n')
    length(lines) >= 9 || error("head.txt is not complete")
    lines[1] == "format $FORMAT" || error("unknown format: $(first(lines[1], 60)); wanted $FORMAT")
    top = map(zip(lines[2:5], ("stage", "unit", "piece", "bundle"))) do (line, name)
        words = split(line, ' ')
        length(words) == 2 && words[1] == name && !isempty(words[2]) || error("head.txt: wanted the line $name")
        String(words[2])
    end
    top[1] in STAGES || error("head.txt: unknown stage $(top[1])")
    top[4] == bundle || error("head.txt belongs to the bundle $(top[4]), not to $bundle")
    name, size_ = fields(lines[6], "file", ("name", "bytes"))
    name == "data.bin" || error("head.txt: file name")
    total = whole(size_, 8, "bytes")
    q = 7
    raw = Vector{Vector{String}}()
    while q <= length(lines) && startswith(lines[q], "call ")
        push!(raw, fields(lines[q], "call", ("line", "n", "op", "type", "pairs", "M", "K", "N", "J", "kept", "places",
                                             "A", "B", "C")))
        q += 1
    end
    offsets, sizes, sums = Int[], Int[], String[]
    while q <= length(lines) && startswith(lines[q], "data ")
        id, offset, count, sum_ = fields(lines[q], "data", ("id", "offset", "bytes", "sha256"))
        id == "d$(length(sizes)+1)" || error("head.txt: the array $id is not the next one")
        whole(offset, 0, "offset") == (isempty(sizes) ? 0 : offsets[end] + sizes[end]) ||
            error("head.txt: the array $id does not begin where the one before ends")
        occursin(r"\A[0-9a-f]{64}\z", sum_) || error("head.txt: the sum of $id")
        push!(offsets, whole(offset, 0, "offset")); push!(sizes, whole(count, 8, "bytes")); push!(sums, sum_)
        q += 1
    end
    q == length(lines) || error("head.txt: a line that is not at its place: $(first(lines[q > length(lines) ? end : q], 60))")
    calls, arrays = fields(lines[q], "end", ("calls", "arrays"))
    whole(calls, 1, "calls") == length(raw) && whole(arrays, 1, "arrays") == length(sizes) ||
        error("head.txt: the numbers of calls and arrays do not fit the last line")
    offsets[end] + sizes[end] == total || error("head.txt: the arrays do not fill data.bin")

    list, used, seen = Call[], falses(length(sizes)), Set{Tuple{String,Int}}()
    for f in raw
        line, op, type, places = f[1], f[3], f[4], f[11]
        occursin(r"\A[A-Za-z0-9_./]+:[1-9][0-9]*\z", line) || error("head.txt: line=$line")
        n = whole(f[2], 1, "n")
        (line, n) in seen && error("head.txt: the call $n of $line is there twice")
        push!(seen, (line, n))
        op in ("mm", "bmm", "mv", "dot") || error("head.txt: op=$op")
        type in ("real", "complex") || error("head.txt: type=$type")
        s = type == "complex" ? 2 : 1
        pairs, M, K, N, J, kept = (whole(f[x], 1, name) for (x, name) in
                                   ((5, "pairs"), (6, "M"), (7, "K"), (8, "N"), (9, "J"), (10, "kept")))
        (op == "bmm" || pairs == 1) && (op != "mv" || N == 1) && (op != "dot" || M == N == 1) ||
            error("head.txt: the shape does not fit op=$op")
        J == s * K || error("head.txt: J=$J does not fit K=$K, type=$type")
        check_places(places, kept, K)
        ids = map(zip(f[12:14], ((pairs, M, kept), (pairs, kept, N), (pairs, M, N)))) do (id, shape)
            k = startswith(id, "d") ? whole(id[2:end], 1, "an id") : error("head.txt: the id $id")
            k <= length(sizes) || error("head.txt: there is no array $id")
            sizes[k] == product(8, s, shape...) || error("head.txt: the array $id has another size than the call wants")
            used[k] = true
            k
        end
        push!(list, Call(line, n, op, s == 2, pairs, M, K, N, J, kept, (ids[1], ids[2], ids[3])))
    end
    all(used) || error("head.txt: an array that no call uses")
    return Head(top..., total, list, offsets, sizes, sums)
end

# -------------------------------------------------------------------------------------------------- the files
kv(line) = Dict(String(a) => String(b) for (a, b) in (split(t, '='; limit = 2) for t in split(line) if '=' in t))
sum_of(path) = bytes2hex(open(sha256, path))

"Written whole and on disk before its name appears: the data of a bundle are deleted only after this."
function atomic_write(path, lines)
    tmp = "$path.$(getpid()).$(rand(UInt32)).tmp"
    open(tmp, "w") do io
        foreach(l -> println(io, l), lines)
        flush(io)
        ccall(:fsync, Cint, (Cint,), fd(io)) == 0 || error("fsync of $tmp failed")
    end
    mv(tmp, path; force = true)
end

"What made a result: this file and the packages. The summary asks for one value of it."
const MADE = Ref("")
function made()
    isempty(MADE[]) && (MADE[] = "made script=$(sum_of(@__FILE__)) arblib=$(pkgversion(Arblib)) " *
                                 "flint_jll=$(pkgversion(Arblib.FLINT_jll)) julia=$VERSION checker=4")
    return MADE[]
end

settings(method, cut::Cut) =
    "method name=$method columns=$(cut.columns) inner=$(cut.inner) rows=$(cut.rows) balls=$(cut.balls) product=$(cut.product)"

"data.bin as doubles, read in place and only for reading. unmap! gives the memory back at once: a deleted file of
/dev/shm would else keep its memory until Julia's collector comes by."
function map_doubles(path, bytes::Int)
    ENDIAN_BOM == 0x04030201 || error("this machine is not little-endian")
    isfile(path) && filesize(path) == bytes && bytes % 8 == 0 || error("data.bin is missing or has another size")
    return open(io -> Mmap.mmap(io, Vector{Float64}, div(bytes, 8), 0; grow = false, shared = true), path, "r")
end
unmap!(D::Vector{Float64}) = finalize(D.ref.mem)

"Tests one bundle. Returns (passed, lines of the result file). Throws if it cannot test (no result then)."
function check_bundle(w::Work, folder; method = :auto)
    raw = read(joinpath(folder, "head.txt"))
    head = read_head(raw, String(basename(folder)))
    sort(readdir(folder)) == ["data.bin", "head.txt"] || error("the folder of the bundle has other files")
    D = map_doubles(joinpath(folder, "data.bin"), head.bytes)
    try
        return check_mapped(w, head, bytes2hex(sha256(raw)), D, method)
    finally
        free!(w)
        unmap!(D)                                                # nobody may use D after this line
    end
end

function check_mapped(w::Work, head::Head, head_sum, D::Vector{Float64}, method)
    out = ["format $FORMAT", "bundle name=$(head.bundle) head_sha256=$head_sum", "stage $(head.stage)",
           "unit $(head.unit)", "piece $(head.piece)", made(), settings(method, w.cut)]
    passes = true
    summed = falses(length(head.sizes))
    for c in head.calls
        started = time()
        for k in c.arrays                                        # each array once a bundle, before its first use
            summed[k] && continue
            sum_of_doubles(D, div(head.offsets[k], 8)+1:div(head.offsets[k] + head.sizes[k], 8)) == head.sums[k] ||
                error("the array d$k has another sum than head.txt says")
            summed[k] = true
        end
        row = rowof(head.stage, c.line)
        rule = row === nothing ? "none" : row[5]
        lossy = rule == "loss" || rule == "report" || (rule == "type" && c.cplx)
        a, b, r = (div(head.offsets[k], 8) + 1 for k in c.arrays)
        tag = 2 * (row === nothing ? 0 : findfirst(==(row), TABLE)) + c.cplx
        by = copy(w.by)
        t, used = check_call(w, D, a, b, r, c.cplx, c.pairs, c.M, c.K, c.kept, c.N, lossy; method, tag)
        t.numbers == c.pairs * c.M * c.N * (c.cplx ? 2 : 1) == judged(t) || error("the counts of a call do not add up")
        limit = row === nothing ? 0 : (c.cplx ? row[7] : row[6])
        above = limit > 0 && c.J > limit ? 1 : 0
        asked = rule != "report"
        wrong = row === nothing || above == 1 || (asked && passed(t) + t.accepted != t.numbers)
        wrong && (passes = false)
        push!(out, "call line=$(c.line) n=$(c.n) op=$(c.op) type=$(c.cplx ? "complex" : "real") J=$(c.J) K=$(c.K) " *
                   "kept=$(c.kept) places=$used entries=$(c.pairs*c.M*c.N) numbers=$(t.numbers) passed=$(passed(t)) " *
                   "equal=$(t.equal) quick=$(t.quick) sums=$(t.sums) again=$(t.again) accepted=$(t.accepted) failed=$(t.failed) " *
                   "untested=$(t.untested) above=$above table=$(row === nothing ? 0 : 1) products=$(used*c.M*c.N) " *
                   join("$way=$(w.by[k]-by[k]) " for (k, way) in enumerate(WAYS)) * @sprintf("seconds=%.3f", time() - started))
        if wrong || t.failed > 0
            row === nothing && push!(out, "why line=$(c.line) n=$(c.n) this line is not in the table of $(head.stage)")
            above == 1 && push!(out, "why line=$(c.line) n=$(c.n) J=$(c.J) is above the J of the page, $limit")
            for text in t.why
                push!(out, "why line=$(c.line) n=$(c.n) $text")
            end
        end
    end
    push!(out, "end calls=$(length(head.calls)) status=$(passes ? "PASS" : "FAIL")")
    return passes, out
end

"(status, head sum) of a result file of this format, or nothing."
function result_of(path)
    isfile(path) || return nothing
    lines = readlines(path)
    length(lines) > 7 && lines[1] == "format $FORMAT" && startswith(lines[end], "end ") || return nothing
    return (kv(lines[end])["status"], kv(lines[2])["head_sha256"])
end

"One process takes a bundle by making its folder in claims. A claim of a job named in reclaim is taken over."
function claim(claims, b, job, reclaim)
    folder = joinpath(claims, b)
    for attempt in 1:2
        try
            mkdir(folder)
            write(joinpath(folder, "owner"), job)
            return true
        catch
            attempt == 1 || return false
            try
                owner = isfile(joinpath(folder, "owner")) ? read(joinpath(folder, "owner"), String) : "unknown"
                owner in reclaim || return false
                Base.Filesystem.rename(folder, "$folder.old.$(rand(UInt32))")     # only one process can do this
            catch
                return false
            end
        end
    end
    return false
end

release(claims, b) = rm(joinpath(claims, b); recursive = true, force = true)

"Removes a tested bundle. Another process may remove it at the same time: that is no error."
function remove(folder)
    try
        rm(folder; recursive = true, force = true)
    catch
    end
    return nothing
end

"The first calls of a process also compile: they are made on a small product, so that no time of theirs is measured."
function warm_up!(w::Work)
    rng = Xoshiro(1)
    M, K, N = 20, 44, 18
    A, B = randn(rng, M, K), randn(rng, K, N)
    D = vcat(vec(permutedims(A)), vec(permutedims(B)), vec(permutedims(A * B)))
    for method in (WAYS..., :auto)
        t, _ = check_call(w, D, 1, 1 + M * K, 1 + M * K + K * N, false, 1, M, K, K, N, false; method)
        passed(t) == M * N || error("a right product does not pass: the program does not work here")
    end
    free!(w)
    empty!(w.rates)
    fill!(w.by, 0)
    return w
end

"A result that another checker wrote meanwhile: true if it stays. A FAIL is never replaced, a PASS only by a FAIL."
keeps_other(before, ok::Bool) = before !== nothing && (ok || before[1] != "PASS")

function check_dir(out; method = :auto, cut = CUT, keep = false, reclaim = String[],
                   job = "$(gethostname()).$(getpid())", idle_minutes = 0.0)
    queue, results, claims, failed, errors = (joinpath(out, x) for x in
                                              ("queue", "results", "claims", "failed", "errors"))
    sizeof(ArbS) == BALL && sizeof(Arblib.mag_struct) == 16 || error("another FLINT: the sizes of its numbers differ")
    fast = find_fast_sha!()
    println("check: job $job, one thread, OPENBLAS_NUM_THREADS=$(ENV["OPENBLAS_NUM_THREADS"]), OUT $out, " *
            "idle-minutes $idle_minutes, keep $keep, reclaim $(isempty(reclaim) ? "none" : join(reclaim, ',')), SHA-256 by " *
            "$(fast ? "libcrypto" : "the package SHA (slow)"), $(settings(method, cut)), $(made())")
    flush(stdout)
    w = warm_up!(Work(cut))
    done = bad = 0
    mine_failed = Set{String}()                  # an error here: not tried again by this process
    left = String[]
    idle_since = time()
    while true
        names = isdir(queue) ? sort([b for b in readdir(queue) if !endswith(b, ".tmp")]) : String[]
        isempty(names) || foreach(mkpath, (results, claims, failed, errors))
        taken = nothing
        empty!(left)
        for b in names
            path = joinpath(results, b * ".txt")
            r = result_of(path)
            if r !== nothing
                # a passed bundle that its checker did not get to delete
                status, head = r
                if status == "PASS" && !keep
                    try
                        h = joinpath(queue, b, "head.txt")
                        (!isfile(h) || sum_of(h) == head) && remove(joinpath(queue, b))
                    catch
                    end
                end
                continue
            end
            b in mine_failed && continue
            if claim(claims, b, job, reclaim)
                if result_of(path) === nothing
                    taken = b
                    break
                end
                release(claims, b)
            else
                push!(left, b)
            end
        end
        if taken === nothing
            time() - idle_since >= 60 * idle_minutes && break
            sleep(5)
            continue
        end
        b = taken
        folder = joinpath(queue, b)
        started = time()
        ok, lines = try
            check_bundle(w, folder; method)
        catch e
            release(claims, b)
            e isa InterruptException && rethrow()
            text = first(split(sprint(showerror, e), '\n'))
            atomic_write(joinpath(errors, b * ".txt"), ["bundle $b", "job $job", "error $text"])
            println("bundle $b: ERROR, not tested, left in the queue: $text")
            flush(stdout)
            push!(mine_failed, b)
            continue
        end
        path = joinpath(results, b * ".txt")
        before = result_of(path)
        if keeps_other(before, ok)
            before[1] == "PASS" || (bad += 1)
            println("bundle $b: another job has written $(before[1]), here $(ok ? "PASS" : "FAIL"); nothing is overwritten")
            continue
        end
        atomic_write(path, lines)
        done += 1
        ok || (bad += 1)
        @printf("bundle %s: %s (%.1f s)\n", b, ok ? "PASS" : "FAIL", time() - started)
        ok || foreach(l -> startswith(l, "why ") && println("  ", l), lines)
        flush(stdout)
        if !ok
            isdir(folder) && mv(folder, joinpath(failed, b))
        elseif !keep
            remove(folder)                                      # the exporter's own files, tested, the result on disk
        end
        idle_since = time()
    end
    @printf("check run: %d bundles tested, %d failed, %d errors, %d claimed by others without a result; numbers judged by %s; largest memory of the process %.2f GB (with the pages of data.bin)\n",
            done, bad, length(mine_failed), length(left), join(("$way $n" for (way, n) in zip(WAYS, w.by)), ", "), Sys.maxrss() / 1e9)
    (bad > 0 || !isempty(mine_failed)) && return 1
    return done > 0 && isempty(left) ? 0 : 3
end

# -------------------------------------------------------------------------------------------------- the summary
const STAGES = ("bounds_second_model", "cell_models", "holds")
const UNITS = Dict("bounds_second_model" => 11, "cell_models" => 91, "holds" => 6)
const SOUND = "memory mode=Enabled errors=0"
const COUNTS = ("numbers", "passed", "equal", "quick", "sums", "accepted", "failed", "untested", "products")

"The call lines of a result, each with its counts added up again. Returns (calls, what is wrong)."
function calls_of(lines)
    calls, wrong = Dict{String,String}[], String[]
    for l in lines
        startswith(l, "call ") || continue
        d = kv(l)
        n = Dict(x => parse(Int, d[x]) for x in COUNTS)
        n["passed"] + n["accepted"] + n["failed"] + n["untested"] == n["numbers"] &&
            n["equal"] + n["quick"] + n["sums"] == n["passed"] &&
            n["numbers"] == parse(Int, d["entries"]) * (d["type"] == "complex" ? 2 : 1) &&
            parse(Int, d["J"]) == parse(Int, d["K"]) * (d["type"] == "complex" ? 2 : 1) ||
            push!(wrong, "the counts of $(d["line"]) call $(d["n"]) do not add up")
        push!(calls, d)
    end
    return calls, wrong
end

"expect: stage => number of units that must have passed. Returns true only if the last line says PASSED."
function final_report(out, expect::Dict{String,Int})
    problems = String[]
    results = Dict{String,Any}()             # bundle => (head sum, status, calls, piece, stage, unit)
    made_by, cuts = Set{String}(), Set{String}()
    per = Dict{Tuple{String,String},Vector{Int}}()     # calls, then COUNTS
    hours = Dict{Tuple{String,String},Float64}()
    jrange = Dict{Tuple{String,String,String,String},Tuple{Int,Int}}()
    folder = joinpath(out, "results")
    for name in (isdir(folder) ? sort(readdir(folder)) : String[])
        endswith(name, ".txt") || continue
        lines = readlines(joinpath(folder, name))
        if length(lines) < 8 || !startswith(lines[end], "end ") || lines[1] != "format $FORMAT"
            push!(problems, "result $name is not complete, or not of format $FORMAT")
            continue
        end
        head = kv(lines[2])
        one = Dict(split(l)[1] => split(l)[2] for l in lines if length(split(l)) == 2)
        status = kv(lines[end])["status"]
        calls, wrong = calls_of(lines)
        append!(problems, ("result $name: $x" for x in wrong))
        parse(Int, kv(lines[end])["calls"]) == length(calls) || push!(problems, "result $name: calls are missing")
        stage, unit, piece = String(one["stage"]), String(one["unit"]), String(one["piece"])
        head["name"] * ".txt" == name || push!(problems, "result $name belongs to the bundle $(head["name"])")
        for d in calls                       # said once more here, not taken from the status alone
            row = rowof(stage, d["line"])
            top = row === nothing ? 0 : d["type"] == "complex" ? row[7] : row[6]
            fine = row !== nothing && d["above"] == "0" && d["table"] == "1" && (top == 0 || parse(Int, d["J"]) <= top) &&
                   (row[5] == "report" || parse(Int, d["passed"]) + parse(Int, d["accepted"]) == parse(Int, d["numbers"]))
            fine || status != "PASS" || push!(problems, "result $name: PASS, but $(d["line"]) call $(d["n"]) is not in order")
        end
        results[head["name"]] = (head["head_sha256"], status, calls, piece, stage, unit)
        status == "PASS" || push!(problems, "bundle $(head["name"]) did not pass")
        own = [l for l in lines if startswith(l, "made ")]
        own == [made()] || push!(problems, "result $name was not made by this checker with these packages: " *
                                           (isempty(own) ? "it does not say by which" : own[1]))
        union!(made_by, own)
        union!(cuts, (l for l in lines if startswith(l, "method ")))
        for d in calls
            key = (stage, d["line"])
            v = get!(per, key, zeros(Int, 1 + length(COUNTS)))
            v .+= [1, (parse(Int, d[x]) for x in COUNTS)...]
            hours[key] = get(hours, key, 0.0) + parse(Float64, d["seconds"]) / 3600
            J = parse(Int, d["J"])
            k = (stage, unit, piece, d["line"])
            lo, hi = get(jrange, k, (J, J))
            jrange[k] = (min(lo, J), max(hi, J))
        end
    end
    length(made_by) <= 1 || push!(problems, "results of different versions of the checker: $(length(made_by))")
    failed = joinpath(out, "failed")
    isdir(failed) && !isempty(readdir(failed)) && push!(problems, "there are bundles in OUT/failed")
    queue = joinpath(out, "queue")
    unchecked = isdir(queue) ? count(b -> !endswith(b, ".tmp") && !haskey(results, b), readdir(queue)) : 0
    unchecked == 0 || push!(problems, "$unchecked bundles in OUT/queue have no result")
    for ((stage, unit, _, place), (lo, hi)) in jrange
        place == "bounds/cell_polynomials.py:337" && lo + hi > 100 &&
            push!(problems, "$stage/$unit: line 337, the two J are together above 100")
    end

    # A unit is settled only by ONE piece (one execution): every call of it in a passed, complete bundle.
    units = Dict{Tuple{String,String},Any}()     # (stage, unit) => (calls by line, settled, fewest missing)
    held = Dict{Tuple{String,String},Vector{String}}()     # (stage, unit) => why a clean piece does not count
    sums = Set{Tuple{String,String,String}}()    # (script, checked, package) of the clean pieces
    folder = joinpath(out, "pieces")
    for name in (isdir(folder) ? sort(readdir(folder)) : String[])
        endswith(name, ".txt") || continue
        lines = readlines(joinpath(folder, name))
        if length(lines) < 3 || lines[1] != "format $FORMAT" || lines[end] != "finished 1"
            push!(problems, "piece record $name is not complete, or not of format $FORMAT")
            continue
        end
        one = Dict(split(l)[1] => split(l)[2] for l in lines if length(split(l)) == 2)
        stage, unit, piece = String(one["stage"]), String(one["unit"]), String(one["piece"])
        if !(stage in STAGES) || piece * ".txt" != name
            push!(problems, "piece record $name: unknown stage, or the record of another piece")
            continue
        end
        u = get!(units, (stage, unit), (total = Dict{String,Int}(), settled = Ref(false), missing_ = Ref(-1)))
        if !("clean 1" in lines && SOUND in lines)
            push!(problems, "$stage/$unit: a recomputation was not clean (piece $name)")
            continue
        end
        push!(sums, (String(one["script"]), String(one["checked"]), String(one["package"])))
        # "problem" beside "clean 1" contradicts itself: a PROBLEM. A piece that says itself that it is not whole
        # ("notexported"), or whose program is not known, only does not count: a later whole execution may.
        for l in lines
            startswith(l, "problem ") && push!(problems, "$stage/$unit: the piece $name is clean and says: $l")
        end
        against = [l for l in lines if startswith(l, "problem ") || startswith(l, "notexported ") || l == "package not_read"]
        isempty(against) || push!(get!(held, (stage, unit), String[]), "piece $name says: $(against[1])")
        total, got, numbers = Dict{String,Int}(), Dict{String,Set{Int}}(), Dict{String,Int}()
        for l in lines
            startswith(l, "line ") || continue
            d = kv(l)
            total[d["line"]] = parse(Int, d["calls"])
            numbers[d["line"]] = parse(Int, d["numbers"])
            get!(u.total, d["line"], total[d["line"]]) == total[d["line"]] ||
                push!(problems, "$stage/$unit: the number of calls at $(d["line"]) differs between pieces")
            got[d["line"]] = Set{Int}()
        end
        found = Dict(place => 0 for place in keys(total))          # numbers judged by Arb in the passed bundles
        for l in lines
            startswith(l, "bundle ") || continue
            d = kv(l)
            r = get(results, d["name"], nothing)
            if r === nothing
                continue                                  # its calls are missing
            elseif r[1] != d["head_sha256"]
                push!(problems, "bundle $(d["name"]): the result belongs to another head.txt")
            elseif (r[4], r[5], r[6]) != (piece, stage, unit)
                push!(problems, "bundle $(d["name"]): the result belongs to another piece")
            elseif r[2] == "PASS"
                for call in r[3]
                    if !haskey(got, call["line"])
                        push!(problems, "bundle $(d["name"]): the piece does not know the line $(call["line"])")
                        continue
                    end
                    n = parse(Int, call["n"])
                    n in got[call["line"]] && push!(problems, "piece $piece: $(call["line"]) call $n is there twice")
                    push!(got[call["line"]], n)
                    found[call["line"]] += parse(Int, call["numbers"])
                end
            end
        end
        miss = sum(length(setdiff(Set(1:t), got[place])) for (place, t) in total; init = 0)
        if !isempty(total) && miss == 0
            differ = [place for place in keys(total) if found[place] != numbers[place]]
            for place in sort(differ)
                push!(problems, "$stage/$unit: $place: Arb judged $(found[place]) numbers, the card check counted " *
                                "$(numbers[place]) (piece $name)")
            end
            isempty(differ) && isempty(against) && (u.settled[] = true)
        end
        u.missing_[] = u.missing_[] < 0 ? miss : min(u.missing_[], miss)
    end
    length(sums) <= 1 || push!(problems, "pieces of different versions of the exporter, the check or the program")

    passed_units = Dict(s => 0 for s in STAGES)
    seen_units = Dict(s => 0 for s in STAGES)
    for ((stage, unit), u) in units
        seen_units[stage] += 1
        if u.settled[]
            passed_units[stage] += 1
        elseif u.missing_[] < 0
            push!(problems, "$stage/$unit: no clean piece")
        else
            push!(problems, "$stage/$unit: no one piece has all calls tested and passed " *
                            "(at least $(u.missing_[]) missing)" *
                            join(("; " * w for w in get(held, (stage, unit), String[]))))
        end
    end
    isempty(expect) && push!(problems, "nothing was expected (--expect): no statement")
    for (stage, n) in expect
        stage in STAGES || (push!(problems, "unknown stage $stage"); continue)
        n > 0 || push!(problems, "0 units expected of $stage")
        passed_units[stage] >= n || push!(problems, "$stage: $(passed_units[stage]) units passed, $n expected")
    end
    for row in TABLE
        stage = row[1]
        passed_units[stage] == UNITS[stage] || continue
        any(haskey(per, (stage, "$(row[2]):$n")) for n in row[3]:row[4]) ||
            push!(problems, "$stage: all units, but no product at $(row[2]):$(row[3])")
    end

    println("by line of the program (a complex entry has two numbers); hours: processor-hours, measured")
    for row in TABLE, n in row[3]:row[4]
        stage, place = row[1], "$(row[2]):$n"
        v = get(per, (stage, place), nothing)
        if v === nothing
            row[3] == row[4] && println("  $stage $place: no product in these results")
        else
            println("  $stage $place: calls $(v[1]), numbers $(v[2]), passed $(v[3]) (exact $(v[4]), by rule Q $(v[5]), " *
                    "with S $(v[6])), not finite and accepted $(v[7]), failed $(v[8]), not settled $(v[9]); " *
                    @sprintf("products %.3g, hours %.3f", v[10], hours[(stage, place)]) *
                    (row[5] == "report" ? "; a proposal, nothing is asked" : ""))
        end
    end
    @printf("hours in all %.2f\n", sum(values(hours); init = 0.0))
    foreach(c -> println("  ", c), sort(collect(cuts)))
    foreach(c -> println("  ", c), sort(collect(made_by)))
    foreach(s -> println("  exporter $(s[1]), card check $(s[2]), program $(s[3])"), sort(collect(sums)))
    for stage in STAGES
        names = sort([unit for ((s, unit), u) in units if s == stage && u.settled[]])
        isempty(names) || println("  units passed, $stage: ", join(names, " "))
    end
    accepted = sum((v[1+findfirst(==("accepted"), COUNTS)] for v in values(per)); init = 0)
    println("  numbers accepted as not finite: $accepted")
    folder = joinpath(out, "errors")
    for name in (isdir(folder) ? sort(readdir(folder)) : String[])
        println("NOTE: a bundle could once not be tested: ", join(readlines(joinpath(folder, name)), " | "))
    end
    foreach(p -> println("PROBLEM: ", p), problems)
    covered = join(("$s $(passed_units[s]) of $(UNITS[s]) units" for s in STAGES if seen_units[s] > 0), "; ")
    whole_ = all(s -> passed_units[s] == UNITS[s], STAGES)
    ok = isempty(problems) && !isempty(per)
    if ok
        condition = passed_units["cell_models"] > 0 && passed_units["bounds_second_model"] < UNITS["bounds_second_model"]
        println("ARB CHECK PASSED for $covered" *
                (condition ? ". The units of cell_models are passed only under the condition that all units of " *
                             "bounds_second_model pass" : "") *
                (whole_ ? "" : ". THIS IS NOT THE WHOLE OF P4.") *
                (accepted == 0 ? "" : " (Numbers accepted as not finite: $accepted.)"))
    else
        println("ARB CHECK NOT SETTLED for $covered: $(length(problems)) problems above")
    end
    return ok
end

# -------------------------------------------------------------------------------------------------- self-test
# The right answers come from whole numbers of any size (GMP), not from FLINT and not from the kernel above.

# The product of the ways "cut" and "long" that is tried now: `both` runs a part with the one of PRODUCT and all ways, then
# with the other one and these two ways.
const TRY = Ref(PRODUCT)
trial(columns = CUT.columns, inner = CUT.inner, rows = CUT.rows, balls = CUT.balls) = Cut(columns, inner, rows, balls, TRY[])
ways() = TRY[] == PRODUCT ? WAYS : (:cut, :long)
function both(part)
    return wrong -> begin
        part(wrong)
        TRY[] = PRODUCT == :arb ? :whole : :arb
        try
            part(wrong)
        finally
            TRY[] = PRODUCT
        end
    end
end

"Doubles as whole numbers with one common power of two: v = n * 2^e."
function wholes(v)
    parts = map(Base.decompose, v)                               # (num, pow, sign)
    e = minimum((p[2] for p in parts if p[1] != 0); init = 0)
    return [p[1] == 0 ? big(0) : (BigInt(p[1]) * p[3]) << (p[2] - e) for p in parts], e
end
const UNIT = 2148                                                # sums are kept as whole numbers times 2^-2148
whole_c(c::Float64) = (w = Base.decompose(c); (BigInt(w[1]) * w[3]) << (w[2] + UNIT))

"For every double of C (in the order of data.bin): the exact sum and the sum of the moduli, times 2^2148."
function exact_sums(A, B, cplx, pairs, M, K, N)
    a, ea = wholes(A)
    b, eb = wholes(B)
    w = cplx ? 2 : 1
    sums, sizes = BigInt[], BigInt[]
    q = big(0)
    term!(s, S, x, y, minus) = begin
        Base.GMP.MPZ.mul!(q, x, y)
        minus ? Base.GMP.MPZ.sub!(s, q) : Base.GMP.MPZ.add!(s, q)
        q < 0 ? Base.GMP.MPZ.sub!(S, q) : Base.GMP.MPZ.add!(S, q)
    end
    for p in 0:pairs-1, i in 0:M-1, j in 0:N-1, part in 1:w
        s, S = BigInt(0), BigInt(0)
        for k in 0:K-1
            x = ((p * M + i) * K + k) * w + 1
            y = ((p * K + k) * N + j) * w + 1
            if !cplx
                term!(s, S, a[x], b[y], false)
            elseif part == 1
                term!(s, S, a[x], b[y], false); term!(s, S, a[x+1], b[y+1], true)
            else
                term!(s, S, a[x], b[y+1], false); term!(s, S, a[x+1], b[y], false)
            end
        end
        push!(sums, s << (ea + eb + UNIT)); push!(sizes, S << (ea + eb + UNIT))
    end
    return sums, sizes
end

"20 * 2^53 times the bound, times 2^2148."
bound20(S, J, lossy) = (20J + 1) * S + (lossy ? BigInt(20J) << (UNIT - 1022) : big(0))
"The inequality in whole numbers."
within(c, s, S, J, lossy) =
    isfinite(c) && (S == 0 ? c == 0 : (BigInt(20) << 53) * abs(whole_c(c) - s) < bound20(S, J, lossy))

"Numbers at the edge of the bound (1 to 5 above the sum, 6 to 10 below: two steps to each side), and four others."
function candidate(v, s, S, J, lossy)
    v == 13 && return 0.0
    v == 14 && return nextfloat(0.0)
    setprecision(BigFloat, 5000) do
        unit = BigFloat(2)^(-UNIT) / (big(20) << 53)
        x, b = (big(20) << 53) * s, bound20(S, J, lossy)
        v == 11 && return Float64(x * unit)
        v == 12 && return Float64((x + 2b) * unit)
        v == 15 && return Float64((x + b / 2) * unit)            # half of the bound away: right, but no exact rounding
        return nextfloat(Float64((v <= 5 ? x + b : x - b) * unit), mod1(v, 5) - 3)
    end
end

"Factors (row-major doubles) of several kinds. Returns A, B and whether the line has an allowance."
function made_up(rng, pairs, M, K, N, cplx, kind)
    w = cplx ? 2 : 1
    A, B, lossy = randn(rng, w, K, M, pairs), randn(rng, w, N, K, pairs), false
    if kind == 2                       # very different sizes
        A .*= exp2.(rand(rng, -150:150, size(A))); B .*= exp2.(rand(rng, -150:150, size(B)))
    elseif kind == 3                   # factors >= 0: then |sum| = S, and rule Q is as sharp as it can be
        A .= abs.(A); B .= abs.(B)
    elseif kind == 4                   # denormal numbers, and products below 2^-1074
        A .*= exp2(-520); B .*= exp2(-540); A[1] = nextfloat(0.0); lossy = true
    elseif kind == 5                   # strong cancellation: S is needed nearly everywhere
        h = div(K, 2)
        if h > 0
            A[:, h+1:2h, :, :] .= A[:, 1:h, :, :]
            B[:, :, h+1:2h, :] .= .-B[:, :, 1:h, :] .* (1 .+ exp2(-40) .* randn(rng, w, N, h, pairs))
        end
    elseif kind == 6                   # zeros, one whole row, whole places in A and in B, also -0.0
        A[rand(rng, Float64, size(A)).<0.5] .= 0; A[:, :, 1, :] .= 0; lossy = true
        for k in 1:K
            k % 3 == 1 && K > 2 && (A[:, k, :, :] .= -0.0)
            k % 5 == 2 && K > 2 && (B[:, :, k, :] .= 0)
            k % 7 == 3 && cplx && (A[2, k, :, :] .= 0)
        end
    elseif kind == 7                   # products near 2^-1074 on a line that has no allowance
        A .*= exp2(-530); B .*= exp2(-544)
    elseif kind == 8                   # S far below the allowance: C - sum needs more than 128 bits
        A .*= exp2(-800); B .*= exp2(-814); lossy = true
    end
    return vec(A), vec(B), lossy
end

const SEEN = [0, 0]                    # numbers within and outside the bound that were compared

"One call against the exact answer, every number planted at the edge of the bound or beside it, `rounds` times."
function compare!(wrong, what, A, B, cplx, pairs, M, K, N, lossy; method = :auto, cut = trial(), rounds = 1:14, w = nothing)
    J = (cplx ? 2 : 1) * K
    s, S = exact_sums(A, B, cplx, pairs, M, K, N)
    work = w === nothing ? Work(cut) : w
    for v in rounds
        C = [candidate(mod1(v + 5q, 14), s[q], S[q], J, lossy) for q in eachindex(s)]
        want = [within(C[q], s[q], S[q], J, lossy) for q in eachindex(s)]
        D = vcat(A, B, C)
        c = length(A) + length(B) + 1
        codes = fill(Int8(-1), length(C))
        t, _ = check_call(work, D, 1, length(A) + 1, c, cplx, pairs, M, K, K, N, lossy; method,
                          record = (first = c, codes = codes))
        got = good.(codes)
        SEEN[1] += count(want); SEEN[2] += count(!, want)
        n = count(got .!= want)
        n == 0 || push!(wrong, "$what method=$method: $n of $(length(C)) verdicts are not the exact ones; the first at " *
                               "$(findfirst(got .!= want)), exact says $(want[findfirst(got .!= want)])")
        passed(t) == count(want) && any(==(Int8(-1)), codes) == false ||
            push!(wrong, "$what method=$method: the counts are wrong, or a number has no verdict")
    end
    w === nothing && free!(work)
    return nothing
end

"1. Small shapes, all kinds of numbers, real and complex, one way."
function test_edges(wrong, method, product = PRODUCT)
    rng = Xoshiro(1)
    w = Work(Cut(2048, 16384, 250, 2^21, product))
    for K in (1, 2, 4, 33, 169, 1130), kind in 1:8, cplx in (false, true)
        cplx && K > 169 && continue
        A, B, lossy = made_up(rng, 1, 3, K, 2, cplx, kind)
        compare!(wrong, "edges K=$K kind=$kind cplx=$cplx", A, B, cplx, 1, 3, K, 2, lossy; method, w,
                 rounds = K > 1000 ? (1:3:14) : (1:14))
    end
    free!(w)
end

"2. The cutting: very small pieces, so that every way of cutting is met; every place of every piece is planted."
function test_cuts(wrong)
    rng = Xoshiro(2)
    for cut in (trial(3, 5, 2, 10), trial(4, 7, 3, 1000), trial(1, 1, 1, 1), trial(5, 23, 100, 60), trial(3, 46, 2, 300), trial()), kind in (1, 3, 5, 6),
        (cplx, pairs) in ((false, 1), (true, 2)), method in ways()

        A, B, lossy = made_up(rng, pairs, 7, 23, 11, cplx, kind)
        compare!(wrong, "cuts $cut kind=$kind cplx=$cplx", A, B, cplx, pairs, 7, 23, 11, lossy; method, cut, rounds = (1, 8))
    end
    for n in 1:60, most in 1:70                                  # the ranges themselves
        r = pieces(n, most)
        reduce(vcat, collect.(r)) == 1:n && maximum(length, r) <= most || push!(wrong, "pieces($n, $most)")
    end
end

"""Row 11 of 18 cancels, the others are sums of numbers >= 0. So few numbers need S, and each of them is formed alone,
from the doubles, in pieces of CHUNK places. The planted results of that row: at the edge of the bound, and the sum of
the first CHUNK places alone, which is wrong and which a forgotten piece would pass."""
function test_single(wrong)
    rng = Xoshiro(33)
    M, N, row = 18, 20, 11
    for K in (60, CHUNK, 5000, 2CHUNK + 1), cplx in (false, true), method in ways()
        cplx && K > 5000 && continue
        w, h, J = cplx ? 2 : 1, div(K, 2), (cplx ? 2 : 1) * K
        A, B = abs.(randn(rng, w, K, M)), abs.(randn(rng, w, N, K))
        cplx && (A[2, :, :] .= 0)                                # a real factor: then both parts are sums of one sign
        B[:, :, h+1:2h] .= B[:, :, 1:h] .* (1 .+ exp2(-30) .* randn(rng, w, N, h))
        A[1, h+1:2h, row] .= .-A[1, 1:h, row]
        a, b = vec(A), vec(B)
        s, S = exact_sums(a, b, cplx, 1, M, K, N)
        p = min(K, CHUNK)
        short, _ = exact_sums(vec(A[:, 1:p, :]), vec(B[:, :, 1:p]), cplx, 1, M, p, N)
        one = (row-1)*N*w+1:row*N*w                              # the numbers of the row that cancels
        for v in 1:10
            C = [candidate(11, s[q], S[q], J, false) for q in eachindex(s)]
            for q in one
                C[q] = candidate(mod1(v + q, 10), s[q], S[q], J, false)
                q % 5 == 0 && (C[q] = candidate(11, short[q], S[q], J, false))
            end
            want = [within(C[q], s[q], S[q], J, false) for q in eachindex(s)]
            K > CHUNK && any(q -> q % 5 == 0 && want[q], one) && error("single: the sum of the first piece is no wrong result")
            codes = fill(Int8(-1), length(C))
            work = Work(trial())
            t, _ = check_call(work, vcat(a, b, C), 1, length(a) + 1, length(a) + length(b) + 1, cplx, 1, M, K, K, N, false;
                              method, record = (first = length(a) + length(b) + 1, codes = codes))
            free!(work)
            SEEN[1] += count(want); SEEN[2] += count(!, want)
            good.(codes) == want || push!(wrong, "single K=$K cplx=$cplx method=$method v=$v: $(count(good.(codes) .!= want)) wrong")
            t.quick + t.equal >= (M - 1) * N * w || push!(wrong, "single K=$K: S was formed for too many numbers")
        end
        # half of the bound away: S at 128 bits must be enough, else the first try is wrong and only mended
        C = [candidate(q in one ? 15 : 11, s[q], S[q], J, false) for q in eachindex(s)]
        work = Work(trial())
        t, _ = check_call(work, vcat(a, b, C), 1, length(a) + 1, length(a) + length(b) + 1, cplx, 1, M, K, K, N, false; method)
        free!(work)
        passed(t) == t.numbers && t.sums == N * w && t.again == 0 ||
            push!(wrong, "single K=$K cplx=$cplx method=$method: passed $(passed(t)) of $(t.numbers), with S $(t.sums), at 4400 bits $(t.again)")
    end
end

"3. Blocks as large as FLINT needs them for each of its ways, and above each of the cuts of this program."
function test_blocks(wrong, which_)
    rng = Xoshiro(3)
    shapes = which_ == 1 ? ((70, 90, 64), (300, 45, 40), (18, 60, 2100)) : ((17, 17000, 18), (20, 700, 21))
    for (M, K, N) in shapes, kind in (1, 2, 5, 6), method in (:auto, ways()...)
        K > 10000 && !(kind in (1, 5)) && continue
        method == :dot && M * N > 5000 && continue
        A, B, lossy = made_up(rng, 1, M, K, N, false, kind)
        compare!(wrong, "blocks $M x $K x $N kind=$kind", A, B, false, 1, M, K, N, lossy; method, rounds = 1:1)
    end
    if which_ == 1
        # with strong cancellation S is formed by blocks. A wrong S would be mended at 4400 bits: so that must not be needed
        A, B, _ = made_up(rng, 1, 40, 50, 36, false, 5)
        s, S = exact_sums(A, B, false, 1, 40, 50, 36)
        C = [candidate(15, s[q], S[q], 50, false) for q in eachindex(s)]
        for method in ways()
            w = Work(trial())
            t, _ = check_call(w, vcat(A, B, C), 1, 2001, 3801, false, 1, 40, 50, 50, 36, false; method)
            passed(t) == t.numbers == 1440 && t.sums > 1000 && t.again == 0 ||
                push!(wrong, "cancellation by $method: passed $(passed(t)) of 1440, with S $(t.sums), at 4400 bits $(t.again)")
            free!(w)
        end
        for kind in (1, 6), method in (:auto, ways()...)
            A, B, lossy = made_up(rng, 2, 40, 50, 36, true, kind)
            compare!(wrong, "blocks complex kind=$kind", A, B, true, 2, 40, 50, 36, lossy; method, rounds = 1:1)
        end
    end
end

"4. Numbers so near to the bound that only the exact test decides them: |C - sum| = bound * (1 +- 2^-e), e to 52.
All terms but one are >= 0 and |C| > S, so rule Q is tried at its sharpest place."
function test_fine(wrong)
    rng = Xoshiro(4)
    w = Work(trial())
    near = [0, 0]
    for J in (2, 3, 5, 11, 50, 169, 1130), side in (1, -1), e in 6:2:52, over in (1, -1), lossy in (false, true),
        method in ways()

        x, y = abs.(randn(rng, J)) .+ 0.1, abs.(randn(rng, J)) .+ 0.1
        s0, S0 = exact_sums(x[1:J-1], y[1:J-1], false, 1, 1, J - 1, 1)
        c = setprecision(() -> Float64(BigFloat(s0[1]) * BigFloat(2)^-UNIT), BigFloat, 5000)
        c = nextfloat(c, side * (div(J, 2) + 2))
        # the last term d is chosen so that |c - s0 - d| is the bound times (1 + over 2^-e); S changes only by |d|
        d = 0.0
        for _ in 1:4
            S = S0[1] + abs(whole_c(d))
            d = setprecision(BigFloat, 5000) do
                b = BigFloat(bound20(S, J, lossy)) / (big(20) << 53) * (1 + over * BigFloat(2)^-e)
                Float64((BigFloat(whole_c(c) - s0[1]) - side * b) * BigFloat(2)^-UNIT)
            end
        end
        x[J], y[J] = d, 1.0
        s, S = exact_sums(x, y, false, 1, 1, J, 1)
        want = within(c, s[1], S[1], J, lossy)
        t, _ = check_call(w, vcat(x, y, c), 1, J + 1, 2J + 1, false, 1, 1, J, J, 1, lossy; method)
        near[want ? 1 : 2] += 1
        (passed(t) == 1) == want || push!(wrong, "fine J=$J side=$side e=$e over=$over: exact says $want")
    end
    min(near...) > 1000 || push!(wrong, "fine: the cases do not have both verdicts: $near")
    println("  numbers at the bound times (1 +- 2^-6 to 2^-52): $(near[1]) within, $(near[2]) outside")
    # the direction of each of the small bounds of rule Q, read back as fractions (rho itself: part "whole")
    v = VecS(3)
    small(q) = (e = w.mags[2q-1]; big(w.mags[2q]) // 1 * (e >= 30 ? big(2)^(e - 30) // 1 : 1 // big(2)^(30 - e)))
    R(x) = Rational{BigInt}(x)
    add_error!(z, e) = ccall((:arb_add_error_2exp_si, lib), Cvoid, (P, Int), z, e)
    strict = zeros(Int, 3)
    set_bounds!(w, 121)
    GC.@preserve v w for _ in 1:3000
        x, e = randn(rng) * exp2(rand(rng, -40:40)), rand(rng, -90:30)
        m, rho = MagP(pointer(w.mags)), MagP(pointer(w.mags, 5))
        set_d!(at(v, 1), x); add_error!(at(v, 1), e)
        get_mag!(m, at(v, 1)); a = small(1)
        mag_lower!(m, x); c = small(1)
        mag_mul_lower!(m, m, rho); d = small(1)
        top = abs(R(x)) + R(exp2(e))
        a >= top && c <= abs(R(x)) && d <= c * small(3) || push!(wrong, "a small bound of FLINT has the wrong direction: x=$x")
        a <= top * (1 + 1 // 2^20) && d >= abs(R(x)) * small(3) * (1 - 1 // 2^20) || push!(wrong, "a small bound of FLINT is not near: x=$x")
        strict .+= (a > top, c < abs(R(x)), d < c * small(3))
    end
    all(strict .> 1000) || push!(wrong, "the small bounds were not tried where they round: $strict")
    # rule Q alone, with balls that are not points: whatever it passes must be within the bound with S = |sum|, the
    # least possible S, wherever in the ball C - sum lies. J to 2^38: there the step from |C| to |C| - t is seen.
    tried = taken = 0
    GC.@preserve v w for _ in 1:20000
        J = rand(rng, (1, 2, 4, 10, 121, 2500, 432000, 2^30, 2^38))
        c = randn(rng) * exp2(rand(rng, -900:900))
        top = abs(c) * (J + 0.05) * exp2(-53) * (1 + (rand(rng) - 0.5) * exp2(-rand(rng, 1:40)))
        e = exponent(top) - rand(rng, (1, 2, 5, 20, 60))
        t = (top - exp2(e)) * rand(rng, (1, -1))
        set_d!(at(v, 1), t); add_error!(at(v, 1), e)
        set_bounds!(w, J)
        got = quick(w, at(v, 1), c)
        tried += 1; taken += got
        got || continue
        for x in (R(t) + R(exp2(e)), R(t) - R(exp2(e)))          # the two ends of the ball
            r = x / R(c)
            (big(20) << 53) * abs(r) < (20J + 1) * abs(1 - r) ||
                push!(wrong, "rule Q passes a number outside the bound: C=$c, C-sum=$t +- 2^$e, J=$J")
        end
    end
    0 < taken < tried || push!(wrong, "rule Q: the cases do not have both verdicts")
    println("  rule Q alone: $tried numbers around its bound, $taken passed, each of them against fractions")
    free!(w)
end

"5. Rule Z: places that are 0 are left out, others never; the bound keeps the J of the call."
function test_zero(wrong)
    rng = Xoshiro(5)
    M, K, N = 6, 40, 5
    w = Work(trial())
    index(k, i) = (i - 1) * K + k                                # A[i, k]
    for method in ways(), kind in (1, 3)
        A, B, _ = made_up(rng, 1, M, K, N, false, kind)
        for k in 1:K
            k in (3, 17, 21, 22, 40) && continue
            isodd(k) ? foreach(i -> A[index(k, i)] = isodd(i) ? 0.0 : -0.0, 1:M) : (B[(k-1)*N+1:k*N] .= 0)
        end
        compare!(wrong, "zero places, J=40, 5 kept", A, B, false, 1, M, K, N, false; method, w)
        use(X, Y) = check_call(w, vcat(X, Y, zeros(M * N)), 1, M * K + 1, (M + N) * K + 1, false, 1, M, K, K, N, false; method)[2]
        use(A, B) == 5 || push!(wrong, "zero places: $(use(A, B)) of 40 were used, not 5")
        for i in 1:M                                             # the smallest number, in one row of a zero place
            X = copy(A); X[index(1, i)] = nextfloat(0.0)
            use(X, B) == 6 || push!(wrong, "a place with one number that is not 0, in row $i of A, was left out")
        end
        for j in 1:N
            Y = copy(B); Y[N+j] = -nextfloat(0.0)                # place 2 is 0 in B
            use(A, Y) == 6 || push!(wrong, "a place with one number that is not 0, in column $j of B, was left out")
        end
        X = copy(A); X[index(1, 1)] = nextfloat(0.0)
        compare!(wrong, "a zero place that is not zero", X, B, false, 1, M, K, N, true; method, w, rounds = (1, 7, 11))
        X[index(1, 1)] = 1.0                                     # and one that changes the sums
        compare!(wrong, "a zero place that is not zero", X, B, false, 1, M, K, N, false; method, w)
        s, S = exact_sums(A, B, false, 1, M, K, N)
        right_ = [candidate(11, s[q], S[q], K, false) for q in 1:M*N]
        for v in (Inf, -Inf, NaN)                                # 0 times infinity: nothing may be left out
            Y = copy(B); Y[1] = v                                # place 1 is 0 in A; column 1 cannot be finite
            use(A, Y) == K || push!(wrong, "a place was left out though a number is not finite")
            t, _ = check_call(w, vcat(A, Y, right_), 1, M * K + 1, (M + N) * K + 1, false, 1, M, K, K, N, false; method)
            t.failed == M && passed(t) == M * N - M || push!(wrong, "finite numbers beside 0 * $v: $(t.failed) failed, not $M")
        end
        # the writer's rule Z: the same call with 5 places in the file; J stays 40
        keep = [k for k in 1:K if k in (3, 17, 21, 22, 40)]
        As, Bs = [A[index(k, i)] for i in 1:M for k in keep], [B[(k-1)*N+j] for k in keep for j in 1:N]
        for v in 1:14
            C = [candidate(mod1(v + 5q, 14), s[q], S[q], K, false) for q in 1:M*N]
            want = [within(C[q], s[q], S[q], K, false) for q in 1:M*N]
            codes = fill(Int8(-1), M * N)
            c = length(As) + length(Bs) + 1
            check_call(w, vcat(As, Bs, C), 1, length(As) + 1, c, false, 1, M, K, 5, N, false; method, record = (first = c, codes = codes))
            good.(codes) == want || push!(wrong, "5 of 40 places in the file: the verdicts are not those of the whole call")
            SEEN[1] += count(want); SEEN[2] += count(!, want)
        end
        # a place that is not zero was left out by mistake: right numbers must fail
        C = [candidate(11, s[q], S[q], K, false) for q in 1:M*N]
        As4, Bs4 = [A[index(k, i)] for i in 1:M for k in keep[1:4]], [B[(k-1)*N+j] for k in keep[1:4] for j in 1:N]
        t, _ = check_call(w, vcat(As4, Bs4, C), 1, length(As4) + 1, length(As4) + length(Bs4) + 1, false, 1, M, K, 4, N, false; method)
        t.failed == M * N || push!(wrong, "a place that is not zero was left out of the file, and $(passed(t)) numbers passed")
        As[2] = Inf
        refused = try
            check_call(w, vcat(As, Bs, C), 1, length(As) + 1, length(As) + length(Bs) + 1, false, 1, M, K, 5, N, false; method)
            false
        catch e
            occursin("not finite", sprint(showerror, e))
        end
        refused || push!(wrong, "places left out in the file and a number that is not finite: not refused")
    end
    for method in ways(), (x, y) in ((1, 0), (0, 1), (1, 1))  # complex, one factor (or both) real or imaginary
        A, B, _ = made_up(rng, 2, M, 9, N, true, 1)
        x == 1 && (A[2:2:end] .= 0)
        y == 1 && (B[1:2:end] .= 0)
        compare!(wrong, "complex, zero parts $x $y", A, B, true, 2, M, 9, N, false; method, w, rounds = 1:5)
        _, used = check_call(w, vcat(A, B, zeros(4M * N)), 1, length(A) + 1, length(A) + length(B) + 1, true, 2, M, 9, 9, N, false; method)
        want = x + y == 2 ? 20 : 36                              # both: the real part has no place, one stays
        used == want || push!(wrong, "complex, zero parts $x $y: $used places used, wanted $want of 72")
    end
    for method in ways(), cplx in (false, true)            # nothing but zeros
        A, B = zeros(24), randn(rng, 24)
        n = cplx ? 8 : 4
        for (c, ok) in ((0.0, n), (nextfloat(0.0), n - 1))
            t, _ = check_call(w, vcat(A, B, c, zeros(n - 1)), 1, 25, 49, cplx, 1, 2, cplx ? 6 : 12, cplx ? 6 : 12, 2, true; method)
            passed(t) == ok || push!(wrong, "all factors 0, C=$c: $(passed(t)) of $n passed")
        end
    end
    # balls of an earlier call must never serve again: same shape, C of the first call, other factors in the second
    A, B, _ = made_up(rng, 1, 20, 44, 18, false, 1)
    A2, B2, _ = made_up(rng, 1, 20, 44, 18, false, 1)
    s, S = exact_sums(A, B, false, 1, 20, 44, 18)
    C = [candidate(11, s[q], S[q], 44, false) for q in eachindex(s)]
    for method in ways()
        for (X, Y, ok) in ((A, B, 360), (A2, B, 0), (A, B2, 0), (A, B, 360))
            t, _ = check_call(w, vcat(X, Y, C), 1, 881, 881 + 792, false, 1, 20, 44, 44, 18, false; method)
            passed(t) == ok || push!(wrong, "an old result with new factors: $(passed(t)) of 360 passed, wanted $ok")
        end
    end
    free!(w)
end

"5b. The rules C, D and L one by one, with exact whole numbers (RULES_v4.md): the cut of a line and its bound; the ball for
the difference at both ends of what may be; the lower bound of S; the constants. Then whole calls whose factors have sizes
that go with the row, the column or the place, or that jump."
function test_whole(wrong)
    rng = Xoshiro(55)
    R(x) = Rational{BigInt}(x)
    two(e) = e >= 0 ? big(2)^e // 1 : 1 // big(2)^-e
    say(ok, text) = ok || length(wrong) > 40 || push!(wrong, text)
    w = Work(trial())
    T = at(w.sc, sT)
    exact(q::Z) = (v = BigInt(); ccall((:fmpz_get_mpz, lib), Cvoid, (Ref{BigInt}, Z), v, q); v)
    exact(q::P) = (z = WholeMat(1, 1); ccall((:arb_get_unique_fmpz, lib), Cint, (Z, P), z.entries, q) != 0 || error("the test itself"); exact(z.entries))
    holds(x::BigInt, e::Int) = begin                             # does T contain x 2^e ?
        z = WholeMat(1, 1)
        ccall((:fmpz_set_mpz, lib), Cvoid, (Z, Ref{BigInt}), z.entries, x)
        t = VecS(1)
        GC.@preserve t z w begin
            mul_2exp!(at(t, 1), T, -e)
            ccall((:arb_contains_fmpz, lib), Cint, (P, Z), at(t, 1), z.entries) != 0
        end
    end
    # rule C: each entry, the unit, `lost` and `size`
    values = [0.0, -0.0, nextfloat(0.0), -nextfloat(0.0), 2.0^-1022, prevfloat(2.0^-1022), 1.0, -1.0, prevfloat(2.0), 2.0^1023,
              prevfloat(Inf), -prevfloat(Inf), 0.1]
    worst, lines = 0.0, 0
    2L_BITS >= 54 || say(false, "rule L: two factors have fewer than 54 bits together, FLINT may call a BLAS")
    for M in (WholeMat, MatS), bits in (20, L_BITS, 55, 58, 61, 125), kind in 1:6, places in (1, 2, 11, 40)
        n = 6
        V = randn(rng, n, places)
        kind == 2 && (V .*= exp2.(rand(rng, -70:70, n, places)))
        kind == 3 && (V .*= exp2.(rand(rng, -1000:900, n, places)))
        kind == 4 && (V = rand(rng, values, n, places))
        kind == 5 && (V .*= exp2.(rand(rng, -1074:-1000, n, places)))
        kind == 6 && (V .= [ldexp(prevfloat(1.0), rand(rng, -9:0)) for _ in V])
        for turned in (false, true)
            m = turned ? M(places, n) : M(n, places)
            GC.@preserve m for r in 1:m.r, c in 1:m.c            # old numbers, as in a matrix that is used again
                set_whole!(entry(m, r, c), 7, 0)
            end
            f = cut!(m, turned, (i, k) -> V[i, k], n, places, bits)
            GC.@preserve m for i in 1:n
                lost, total, biggest = false, big(0), big(0)
                for k in 1:places
                    x = R(V[i, k]) * two(-f.unit[i])
                    a = exact(turned ? entry(m, k, i) : entry(m, i, k))
                    a == trunc(BigInt, x) || say(false, "rule C: a wrong whole number, bits=$bits, kind=$kind, v=$(V[i, k])")
                    abs(x) < two(bits) || say(false, "rule C: an entry has more than $bits bits")
                    lost |= a != x
                    biggest = max(biggest, abs(a))
                    V[i, k] == 0 || (total += abs(a) + 1)
                end
                all(==(0), V[i, :]) || maximum(abs.(R.(V[i, :]))) * two(-f.unit[i]) >= two(bits - 54) || say(false, "rule C: the unit is too large")
                maximum(abs.(V[i, :])) < 2.0^-1022 || biggest >= two(bits - 1) || say(false, "rule C: no entry has $bits bits")
                top = big(f.size[i]) << grain(bits)
                f.lost[i] == lost || say(false, "rule C: `lost` is $(f.lost[i]), bits=$bits, kind=$kind")
                total <= top <= total + (big(places) << grain(bits)) || say(false, "rule C: the size of a line is wrong, bits=$bits, kind=$kind")
                lines += 1
            end
        end
    end
    println("  rule C: $lines lines of whole numbers")
    # rule D: T must contain C 2^-u - q - s for every |s| <= e 2^grain, so both ends; and q near its largest size
    seen = zeros(Int, 3)
    GC.@preserve w for round in 1:30000
        way = mod1(round, 3)                                     # 1 short!, 2 difference! with fmpz, 3 with arb
        bits = way == 1 ? rand(rng, 55:61) : rand(rng, (55, 61, 125))
        big_ = way == 1 ? 126 : 2bits + 10
        q = rand(rng, big(0):big(2)^rand(rng, (1, 40, 90, big_ - 1, big_))) * rand(rng, (-1, 1))
        round % 7 == 0 && (q = big(2)^big_ * rand(rng, (-1, 1)))
        u = rand(rng, -900:700)
        x = round % 5 == 0 ? BigFloat(rand(rng, big(0):big(2)^big_)) * rand(rng, (-1, 1)) : BigFloat(q) * (1 + randn(rng) * exp2(-rand(rng, 10:60)))
        round % 11 == 0 && (x = BigFloat(0))
        c = Float64(ldexp(x, u))
        round % 13 == 0 && (c = nextfloat(0.0) * rand(rng, -3:3))
        if round % 17 == 0                                       # C far above q: C 2^-u would not fit into 128 bits
            q = rand(rng, (big(0), q >> 90))
            c = Float64(ldexp(BigFloat(rand(rng, (-1, 1)) * rand(rng, (1, 3, 2^53 - 1))), rand(rng, 70:135) + u))
        elseif round % 19 == 0                                   # C has bits below the unit, nothing was cut off
            n, g = rand(rng, 2^52:2^53-1), rand(rng, -52:-1)
            q = big(n >> -g)
            c = Float64(ldexp(BigFloat(n), g + u))
        end
        isfinite(c) || continue
        e = round % 19 == 0 ? 0 : rand(rng, (0, 1, 4095, 4096, 2^20 - 1, rand(rng, 0:2^20), rand(rng, 0:2^50), 2^55))
        z = way == 3 ? VecS(1) : WholeMat(1, 1)
        GC.@preserve z begin
            if way == 3
                y = WholeMat(1, 1)
                ccall((:fmpz_set_mpz, lib), Cvoid, (Z, Ref{BigInt}), y.entries, q)
                ccall((:arb_set_fmpz, lib), Cvoid, (P, Z), at(z, 1), y.entries)
            else
                ccall((:fmpz_set_mpz, lib), Cvoid, (Z, Ref{BigInt}), z.entries, q)
            end
            v = way == 1 ? short!(w, z.entries, c, u, e, bits) : difference!(w, way == 3 ? at(z, 1) : z.entries, c, u, e, bits)
            isnan(v) && continue
            seen[way] += 1
            more = way == 1 ? 32 : 0
            abs(R(v)) == abs(R(c)) * two(-u - more) || say(false, "rule D: C 2^-u is wrong, way $way, C=$c, u=$u")
            d, s = R(c) * two(-u) - q, big(e) << grain(bits)     # T contains (d +- s) 2^-more
            for y in (d - s, d, d + s)
                k = trailing_zeros(denominator(y))
                holds(numerator(y), -k - more) || say(false, "rule D: the ball does not contain the difference, way $way, bits=$bits, e=$e")
            end
            iszero_(T) && !(d == 0 && e == 0) && say(false, "rule D: T is 0, the difference is not")
        end
    end
    all(>(3000), seen) || say(false, "rule D: too few numbers were tried: $seen")
    println("  rule D: $(sum(seen)) balls, both ends of each")
    # rules Q and L: the constants, and `below` alone: what it passes is within the bound for every S >= q 2^shift
    small(at_) = (x = w.mags[at_]; big(w.mags[at_+1]) // 1 * two(x - 30))
    GC.@preserve w for round in 1:3000
        J = rand(rng, 1:2^rand(rng, 1:40))
        set_bounds!(w, J)
        small(5) <= (big(20)J + 1) // ((big(20) << 53) + 20J + 1) && small(9) <= (big(20)J + 1) // (big(20) << 53) ||
            say(false, "a constant of rule Q or L is too large for J=$J")
        q, z, l = rand(rng, big(0):big(2)^rand(rng, 1:250)), WholeMat(1, 1), MagP(pointer(w.mags, 3))
        GC.@preserve z begin
            ccall((:fmpz_set_mpz, lib), Cvoid, (Z, Ref{BigInt}), z.entries, q)
            ccall((:arb_set_fmpz, lib), Cvoid, (P, Z), at(w.sc, sS), z.entries)
            least!(l, round % 2 == 0 ? z.entries : at(w.sc, sS))
        end
        q * (1 - two(-25)) <= small(3) <= q || say(false, "`least!` is not just below $q")
    end
    tried = taken = 0
    GC.@preserve w for J in (1, 2, 3, 10, 81, 121, 357, 2500, 432000, 2^30, 2^38, 2^40)
        set_bounds!(w, J)
        for (place, value) in ((5, (big(20)J + 1) // ((big(20) << 53) + 20J + 1)), (9, (big(20)J + 1) // (big(20) << 53)))
            value * (1 - two(-25)) < small(place) <= value || say(false, "the constant of rule $(place == 5 ? "Q" : "L") for J=$J")
        end
        z = WholeMat(1, 1)
        GC.@preserve z for _ in 1:1500
            q, shift = rand(rng, big(0):big(2)^rand(rng, (3, 50, 200))), rand(rng, -300:300)
            ccall((:fmpz_set_mpz, lib), Cvoid, (Z, Ref{BigInt}), z.entries, q)
            top = Float64(BigFloat(q) * BigFloat(2)^shift) * (20J + 1) / (20 * 2.0^53) * (1 + (rand(rng) - 0.5) * exp2(-rand(rng, 1:40)))
            e = q == 0 ? 0 : exponent(top) - rand(rng, (1, 5, 20, 60))
            set_d!(T, (top - (q == 0 ? 0.0 : exp2(e))) * rand(rng, (1, -1)))
            q == 0 || ccall((:arb_add_error_2exp_si, lib), Cvoid, (P, Int), T, e)
            got = if rand(rng, Bool)
                below(w, T, z.entries, shift)
            else
                ccall((:arb_set_fmpz, lib), Cvoid, (P, Z), at(w.sc, sS), z.entries)
                below(w, T, at(w.sc, sS), shift)
            end
            tried += 1; taken += got
            got && !(R(top) * (1 - two(-50)) * (big(20) << 53) < (big(20)J + 1) * q * two(shift)) && say(false, "rule L passes a number outside the bound, J=$J")
        end
    end
    0 < taken < tried || say(false, "rule L: the cases do not have both verdicts")
    println("  rule L alone: $tried numbers around its bound, $taken passed")
    # whole calls. sizes: 1 none, 2 rows and columns over 2^+-400, 3 places of A up and of B down (sorted), 4 the same not
    # sorted, 5 each number by itself 2^+-30, 6 by itself 2^+-60, 7 near the smallest and the largest doubles
    for product in (:whole, :arb), way in (:cut, :long), size_ in 1:7, sign_ in 1:3, (M, K, N) in ((7, 1, 9), (5, 11, 12), (4, 130, 6))
        A, B = randn(rng, K, M), randn(rng, N, K)
        sign_ == 2 && (A .= abs.(A); B .= abs.(B))
        if sign_ == 3 && K > 1                                   # every sum cancels: rule L
            h = div(K, 2)
            A[h+1:2h, :] .= A[1:h, :]
            B[:, h+1:2h] .= .-B[:, 1:h] .* (1 .+ exp2(-40) .* randn(rng, N, h))
        end
        if size_ == 2
            A .*= exp2.(rand(rng, -400:400, 1, M)); B .*= exp2.(rand(rng, -400:400, N, 1))
        elseif size_ in (3, 4)
            up = size_ == 3 ? (1:K) : randperm(rng, K)
            A .*= exp2.(up .* (300 / K)); B .*= exp2.(-up' .* (300 / K))
        elseif size_ in (5, 6)
            e = size_ == 5 ? 30 : 60
            A .*= exp2.(rand(rng, -e:e, K, M)); B .*= exp2.(rand(rng, -e:e, N, K))
        elseif size_ == 7
            A .*= [ldexp(1.0, isodd(i) ? 1015 : -1040) for _ in 1:1, i in 1:M]; B .*= [ldexp(1.0, isodd(j) ? -530 : -20) for j in 1:N, _ in 1:1]
        end
        a, b = vec(A), vec(B)
        all(isfinite, a) && all(isfinite, b) || error("the test itself: a factor is not finite")
        cut = Cut(5, 200, 4, 2^21, product)
        x = Work(cut)
        compare!(wrong, "whole $product size=$size_ sign=$sign_ $M x $K x $N", a, b, false, 1, M, K, N, size_ == 7; method = way, w = x, rounds = (1, 6, 9))
        x.by[findfirst(==(way), WAYS)] == 3M * N || say(false, "the way $way was not taken")
        free!(x)
    end
    # which rule passes what: ordinary factors by rule Q from the block, cancelling ones by rule L from the block; and
    # with exactly right numbers nothing is left over at 125 bits (a radius that is too large would show here)
    for product in (:whole, :arb), way in (:cut, :long), cancel in 0:2
        M, K, N = 30, 40, 50
        A, B = abs.(randn(rng, K, M)), abs.(randn(rng, N, K))
        if cancel > 0                                            # the minus sign in B or in A
            A[21:40, :] .= A[1:20, :] .* (cancel == 1 ? 1 : -1)
            B[:, 21:40] .= B[:, 1:20] .* (cancel == 1 ? -1 : 1) .* (1 .+ exp2(-30) .* randn(rng, N, 20))
        end
        s, S = exact_sums(vec(A), vec(B), false, 1, M, K, N)
        C = [candidate(cancel > 0 ? 15 : 11, s[q], S[q], K, false) for q in eachindex(s)]
        x = Work(Cut(7, 16384, 9, 2^21, product))                # many blocks; x.rest is what the last one left over
        t, _ = check_call(x, vcat(vec(A), vec(B), C), 1, M * K + 1, (M + N) * K + 1, false, 1, M, K, K, N, false; method = way)
        passed(t) == M * N && t.again == 0 && (cancel > 0 ? t.sums : t.quick + t.equal) == M * N && isempty(x.rest) ||
            say(false, "whole $product $way cancel=$cancel: with S $(t.sums), by rule Q $(t.quick), left over $(length(x.rest)) of $(M * N)")
        free!(x)
    end
    # zero rows and columns, C = 0 and C = the smallest number there; an infinite C from an overflow, and one that is wrong
    for product in (:whole, :arb), way in (:cut, :long)
        M, K, N = 6, 5, 7
        A, B = randn(rng, K, M), randn(rng, N, K) .* exp2.(rand(rng, -90:90, N, K))
        A[:, 2] .= 0; A[:, 3] .= -0.0; B[4, :] .= 0
        C = reshape([Float64(BigFloat(s) * BigFloat(2)^-UNIT) for s in exact_sums(vec(A), vec(B), false, 1, M, K, N)[1]], N, M)
        C[1, 2] = nextfloat(0.0); C[4, 5] = -1.0; C[2, 3] = -0.0; C[6, 6] = Inf
        x = Work(Cut(2048, 16384, 250, 2^21, product))
        t, _ = check_call(x, vcat(vec(A), vec(B), vec(C)), 1, M * K + 1, (M + N) * K + 1, false, 1, M, K, K, N, true; method = way)
        t.failed == 3 && passed(t) == M * N - 3 || say(false, "whole $product $way: zero rows and columns: $(t.failed) failed, not 3")
        for (C, may, must) in (([Inf, 1e200, -Inf], 2, 0), ([-Inf, 1e200, NaN], 0, 2))
            t, _ = check_call(x, vcat(1e200, [1e200, 1.0, -1e200], C), 1, 2, 5, false, 1, 1, 1, 1, 3, false; method = way)
            t.accepted == may && t.failed == must && passed(t) == 1 || say(false, "whole $product $way: infinity from an overflow: $C")
        end
        free!(x)
    end
    # 80 products of 0.93^2 make 69.2; 69.2 - 64 is what is left of the sum in 128 bits if the factors keep 61 bits
    for product in (:whole, :arb), way in (:cut, :long)
        w = Work(Cut(2048, 16384, 250, 2^21, product))
        t, _ = check_call(w, vcat(fill(0.93, 160), 80 * 0.93^2), 1, 81, 161, false, 1, 1, 80, 80, 1, false; method = way)
        passed(t) == 1 || say(false, "80 products of 0.93^2 do not pass")
        t, _ = check_call(w, vcat(fill(0.93, 160), 80 * 0.93^2 - 64), 1, 81, 161, false, 1, 1, 80, 80, 1, false; method = way)
        t.failed == 1 || say(false, "a sum that is wrong by 2^128 units passes")
        # K = 2^L - 1 products next to 1: the largest sum there is for this K; C wrong by 2^128 units of 61 to 55 bits
        for K in (1, 63, 1023), v in (prevfloat(1.0), 0.999999)
            call(c) = check_call(w, vcat(fill(v, 2K), c), 1, K + 1, 2K + 1, false, 1, 1, K, K, 1, false; method = way)[1]
            passed(call(K * v^2)) == 1 || say(false, "$K products next to 1 do not pass")
            all(call(K * v^2 + z * exp2(128 - 2b)).failed == 1 for z in (1, -1), b in 55:61) ||
                say(false, "$K products next to 1: a sum that is wrong by 2^128 units passes")
        end
    end
    # complex factors: the right sums pass; the sums of the conjugate rows (the sign of the second products forgotten) fail
    for product in (:whole, :arb), way in (:cut, :long)
        M, K, N = 4, 11, 6
        A, B = randn(rng, 2, K, M), randn(rng, 2, N, K)
        A_ = copy(A); A_[2, :, :] .*= -1
        s, S = exact_sums(vec(A), vec(B), true, 1, M, K, N)
        s_, S_ = exact_sums(vec(A_), vec(B), true, 1, M, K, N)
        x = Work(Cut(2048, 16384, 250, 2^21, product))
        for (z, ok) in ((s, 2M * N), (s_, 0))
            C = [candidate(11, z[q], S[q], 2K, false) for q in eachindex(z)]
            count(q -> within(C[q], s[q], S[q], 2K, false), eachindex(C)) == ok || error("the test itself: complex")
            t, _ = check_call(x, vcat(vec(A), vec(B), C), 1, 2M * K + 1, 2(M + N) * K + 1, true, 1, M, K, K, N, false; method = way)
            passed(t) == ok || say(false, "whole $product $way complex: $(passed(t)) of $(2M * N) passed, wanted $ok")
        end
        free!(x)
    end
    # one large and 999 small numbers in a row (or column) that lose their last bits, against a column of ordinary ones: the
    # two sizes of rule C differ by a factor 700. C: the first double outside the bound on the side of the loss, and the
    # last one within it
    for product in (:whole, :arb), turned in (false, true)
        K, x = 1000, Work(Cut(2048, 16384, 250, 2^21, product))
        for _ in 1:20
            a, b = vcat(1.0, exp2(-20) .* rand(rng, K - 1)), 1 .+ rand(rng, K)
            turned && ((a, b) = (b, a))
            s, S = exact_sums(a, b, false, 1, 1, K, 1)
            within(c) = (big(20) << 53) * abs(whole_c(c) - s[1]) < (20K + 1) * S[1]
            c = Float64(BigFloat(s[1]) * BigFloat(2)^-UNIT)
            c -= 1.01 * K * exp2(-53) * c
            while !within(c); c = nextfloat(c); end
            for (c, ok) in ((prevfloat(c), false), (c, true))
                t, _ = check_call(x, vcat(a, b, c), 1, K + 1, 2K + 1, false, 1, 1, K, K, 1, false; method = :cut)
                (passed(t) == 1) == ok || say(false, "whole $product turned=$turned: next to the bound, with a loss: C=$c")
            end
        end
        free!(x)
    end
    # one work space, first a call with a large J, then one with J = 1 and an error of 4 units: the constants are new ones
    for method in WAYS
        x = Work(trial())
        t, _ = check_call(x, vcat(ones(400), 200.0), 1, 201, 401, false, 1, 1, 200, 200, 1, false; method)
        u, _ = check_call(x, [1.0, 1.0, 1.0 + 4 * exp2(-52)], 1, 2, 3, false, 1, 1, 1, 1, 1, false; method)
        passed(t) == 1 && u.failed == 1 || say(false, "a call with J = 1 after one with J = 200, way $method")
        free!(x)
    end
    free!(w)
end

"6. Infinity and NaN, in one entry and inside cut blocks; numbers exactly on the bound."
function test_notfinite(wrong)
    I, Z = Inf, NaN
    cases = [  # A (two numbers), B (two numbers), C, may pass
        ([I, 1.0], [1.0, 1.0], I, true), ([I, 1.0], [1.0, 1.0], 5.0, false), ([I, 1.0], [1.0, 1.0], -I, false),
        ([I, 1.0], [1.0, 1.0], Z, false), ([I, 1.0], [0.0, 1.0], Z, true), ([I, 1.0], [0.0, 1.0], 1.0, false),
        ([I, 1.0], [0.0, 1.0], I, false), ([-I, 1.0], [1.0, 1.0], -I, true), ([-I, 1.0], [1.0, 1.0], I, false),
        ([1e200, 1e200], [1e200, 1e200], I, true), ([1e200, 1e200], [1e200, 1e200], -I, false),
        ([1e200, 1e200], [1e200, 1e200], Z, false), ([1e200, 1e200], [1e200, 1e200], 0.0, false),
        ([1e200, -1e200], [1e200, 1e200], Z, true), ([1e200, -1e200], [1e200, 1e200], -I, true),
        ([1.0, 1.0], [1.0, 1.0], I, false), ([1.0, 1.0], [1.0, 1.0], -I, false), ([1.0, 1.0], [1.0, 1.0], Z, false),
        ([Z, 1.0], [1.0, 1.0], Z, true), ([Z, 1.0], [1.0, 1.0], I, false), ([1.0, 1.0], [Z, 1.0], 1.0, false),
        ([0.0, 0.0], [1.0, 1.0], 0.0, true), ([0.0, 0.0], [1.0, 1.0], nextfloat(0.0), false),
        ([0.0, 1.0], [I, 1.0], 1.0, false), ([0.0, 1.0], [I, 1.0], Z, true), ([0.0, 1.0], [Z, 1.0], 1.0, false),
        ([0.0, 1.0], [Z, 1.0], Z, true), ([0.0, 1.0], [I, 1.0], I, false),
    ]
    w = Work(trial())
    for method in ways(), (k, (a, b, c, ok)) in enumerate(cases), lossy in (false, true)
        t, _ = check_call(w, vcat(a, b, c), 1, 3, 5, false, 1, 1, 2, 2, 1, lossy; method)
        got = passed(t) + t.accepted == 1
        got == ok && t.numbers == 1 || push!(wrong, "$method not finite case $k lossy=$lossy: wanted $ok, got $got")
    end
    # exactly on the bound is no pass: J=4, S=4, |C - sum| = 2^-49 = 16u < 16.2u passes; 24u does not
    for method in ways(), (c, ok) in ((4.0, true), (4.0 + 2.0^-49, true), (nextfloat(4.0 + 2.0^-49), false),
                                            (4.0 - 2.0^-49, true), (4.0 - 2.0^-48, false))
        t, _ = check_call(w, vcat(ones(8), c), 1, 5, 9, false, 1, 1, 4, 4, 1, false; method)
        (passed(t) == 1) == ok || push!(wrong, "$method bound case C=$c: wanted $ok")
    end
    # equality itself: J = 10, S = 10 * 2^-3 and an error of exactly (10 + 1/20) u S does not exist in doubles; with
    # two terms +-: sum = 0, S = 40, J = 2, bound = 2.05 * 40 u = 82 u: C = 82 u is equality, one step below passes
    for method in ways(), (c, ok) in ((82 * 2.0^-53, false), (prevfloat(82 * 2.0^-53), true), (-82 * 2.0^-53, false),
                                            (nextfloat(-82 * 2.0^-53), true))
        t, _ = check_call(w, [4.0, -4.0, 5.0, 5.0, c], 1, 3, 5, false, 1, 1, 2, 2, 1, false; method)
        (passed(t) == 1) == ok || push!(wrong, "$method equality C=$c: wanted $ok")
    end
    # a NaN from an infinite part of a complex factor is accepted; with finite factors it is not
    for method in ways(), (a, want) in (([Inf, 0.0], 2), ([1.0, 0.0], 0))
        t, _ = check_call(w, vcat(a, [1.0, 0.0], [NaN, NaN]), 1, 3, 5, true, 1, 1, 1, 1, 1, false; method)
        t.accepted == want || push!(wrong, "$method complex NaN with a=$a: accepted $(t.accepted), wanted $want")
    end
    # a column of B whose only NaN is in an imaginary part: a finite C there must fail; 2^1021 is not enough for infinity
    for method in ways()
        t, _ = check_call(w, [1.0, 0.0, 1.0, NaN, 1.0, 0.0], 1, 3, 5, true, 1, 1, 1, 1, 1, false; method)
        t.failed == 2 || push!(wrong, "$method NaN in an imaginary part of B, C finite: failed $(t.failed), wanted 2")
        for (y, want) in ((2.0^511, 1), (prevfloat(2.0^511), 0))
            t, _ = check_call(w, [2.0^511, y, Inf], 1, 2, 3, false, 1, 1, 1, 1, 1, false; method)
            t.accepted == want || push!(wrong, "$method infinity where S = 2^511 * $y: accepted $(t.accepted), wanted $want")
        end
    end
    # inside a block that is cut: row 5 has an infinity, column 9 a NaN; the other numbers are judged as ever
    rng = Xoshiro(6)
    M, K, N = 21, 45, 17
    for method in ways(), cut in (trial(), trial(4, 7, 3, 1000), trial(4, 100, 3, 1000)), places in (0, 1)
        A, B, _ = made_up(rng, 1, M, K, N, false, 1)
        places == 1 && foreach(i -> A[(i-1)*K+2] = 0.0, 1:M)     # B is NaN at a place where A is 0
        A[4K+7] = Inf
        B[(places == 1 ? 1 : 30)*N+9] = NaN
        A0, B0 = [isfinite(x) ? x : 0.0 for x in A], [isfinite(x) ? x : 0.0 for x in B]
        s, S = exact_sums(A0, B0, false, 1, M, K, N)
        plant = rand(rng, 0:3, M * N)
        C, want = zeros(M * N), falses(M * N)
        for i in 1:M, j in 1:N
            q = (i - 1) * N + j
            infinite = sign(B[6N+j]) * Inf                       # row 5: +-infinity, by the sign of B[7, j]
            true_ = j == 9 ? NaN : i == 5 ? infinite : candidate(11, s[q], S[q], K, false)
            C[q] = plant[q] == 0 ? (i == 5 || j == 9 ? 1.0 : candidate(12, s[q], S[q], K, false)) : true_
            want[q] = plant[q] != 0
        end
        codes = fill(Int8(-1), M * N)
        x = Work(cut)
        check_call(x, vcat(A, B, C), 1, M * K + 1, (M + N) * K + 1, false, 1, M, K, K, N, false; method,
                   record = (first = (M + N) * K + 1, codes = codes))
        free!(x)
        got = [k in (EQUAL, QUICK, SUMS, ACCEPT) for k in codes]
        got == want || push!(wrong, "$method $cut: a block with infinity and NaN: $(count(got .!= want)) wrong verdicts")
    end
    free!(w)
    println("  $(length(cases)) cases with numbers that are not finite or are zero, 9 at the bound itself, and cut blocks")
end

# ---- the files of the self-test: a small writer of format 3, apart from the exporter's
"Writes OUT/queue/<name>. calls: named tuples (line, n, op, cplx, pairs, M, K, N, J, kept, places, A, B, C). change:
a function that gets the text of head.txt and returns another (a wrong head). Returns the sum of head.txt."
function write_bundle(out, name, stage, unit, piece, calls; change = identity, spoil = nothing)
    folder = joinpath(out, "queue", name)
    mkpath(folder * ".tmp")
    lines, data, ids, size_ = String[], String[], Dict{String,String}(), 0
    open(joinpath(folder * ".tmp", "data.bin"), "w") do io
        for c in calls
            names = map((c.A, c.B, c.C)) do x
                digest = bytes2hex(sha256(reinterpret(UInt8, x)))
                get!(ids, digest) do
                    write(io, x)
                    push!(data, "data id=d$(length(data)+1) offset=$size_ bytes=$(8length(x)) sha256=$digest")
                    size_ += 8 * length(x)
                    "d$(length(data))"
                end
            end
            push!(lines, "call line=$(c.line) n=$(c.n) op=$(c.op) type=$(c.cplx ? "complex" : "real") pairs=$(c.pairs) " *
                         "M=$(c.M) K=$(c.K) N=$(c.N) J=$(c.J) kept=$(c.kept) places=$(c.places) " *
                         "A=$(names[1]) B=$(names[2]) C=$(names[3])")
        end
    end
    text = join(["format $FORMAT", "stage $stage", "unit $unit", "piece $piece", "bundle $name",
                 "file name=data.bin bytes=$size_", lines..., data..., "end calls=$(length(lines)) arrays=$(length(data))"],
                "\n") * "\n"
    text = change(text)
    write(joinpath(folder * ".tmp", "head.txt"), text)
    spoil === nothing || spoil(folder * ".tmp")
    mv(folder * ".tmp", folder)
    return bytes2hex(sha256(text))
end

"Writes OUT/pieces/<piece>.txt. bundles: name => sum; calls: line => (calls, numbers)."
function write_piece(out, piece, stage, unit, bundles, calls; clean = 1, sound = SOUND)
    mkpath(joinpath(out, "pieces"))
    write(joinpath(out, "pieces", piece * ".txt"),
          join(["format $FORMAT", "stage $stage", "unit $unit", "script s", "checked c", "package p", "piece $piece",
                ("bundle name=$a head_sha256=$b" for (a, b) in bundles)...,
                ("line line=$a calls=$(b[1]) numbers=$(b[2]) exported=1-$(b[1])" for (a, b) in calls)...,
                "compare x=0", sound, "clean $clean", "finished 1"], "\n") * "\n")
end

"A call with a right result; keep: the places written (nothing: all). plant: a number of C moved by 2 bounds."
function made_call(rng, line, n, op, cplx, pairs, M, K, N; keep = nothing, plant = 0, kind = 1, lossy = true)
    A, B, _ = made_up(rng, pairs, M, K, N, cplx, kind)
    w = cplx ? 2 : 1
    if keep !== nothing                                          # all other places are 0, in A or in B
        for p in 0:pairs-1, k in setdiff(0:K-1, keep)
            isodd(k) ? foreach(i -> A[((p*M+i)*K+k)*w+1:((p*M+i)*K+k+1)*w] .= 0, 0:M-1) : (B[(p*K+k)*N*w+1:(p*K+k+1)*N*w] .= 0)
        end
    end
    s, S = exact_sums(A, B, cplx, pairs, M, K, N)
    C = [candidate(q == plant ? 12 : 11, s[q], S[q], w * K, lossy) for q in eachindex(s)]
    places = "all"
    if keep !== nothing
        A = [A[((p*M+i)*K+k)*w+x] for p in 0:pairs-1 for i in 0:M-1 for k in keep for x in 1:w]
        B = [B[((p*K+k)*N+j)*w+x] for p in 0:pairs-1 for k in keep for j in 0:N-1 for x in 1:w]
        places = join_places(keep)
    end
    kept = keep === nothing ? K : length(keep)
    return (; line, n, op, cplx, pairs, M, K, N, J = w * K, kept, places, A, B, C)
end

function join_places(keep)
    parts = Vector{Vector{Int}}()
    for k in keep
        !isempty(parts) && parts[end][2] == k - 1 ? (parts[end][2] = k) : push!(parts, [k, k])
    end
    return join((a == b ? "$a" : "$a-$b" for (a, b) in parts), ",")
end

"Runs f with nothing printed, returns (its value, what it printed)."
function quiet(f)
    path, io = mktemp()
    value = try
        redirect_stdout(f, io)
    finally
        close(io)
    end
    text = read(path, String)
    rm(path)
    return value, text
end

const CM = "models/cell_models.py:"

"7. Wrong heads: each must be refused for the reason that is planted, or fail; none may give a PASS."
function test_heads(wrong)
    rng = Xoshiro(7)
    first_call = made_call(rng, CM * "488", 1, "mm", false, 1, 6, 12, 5; keep = [0, 1, 2, 5, 9], lossy = false)
    second = made_call(rng, CM * "724", 1, "mm", false, 1, 4, 9, 3, lossy = false)
    third = made_call(rng, CM * "362", 1, "bmm", true, 2, 3, 13, 4)
    swap(a, b) = t -> (occursin(a, t) || error("the test itself: $a is not in the head"); replace(t, a => b; count = 1))
    L = "places=0-2,5,9"
    cases = [  # what, change of the head, a word of the reason ("" : no error, but the bundle fails)
        ("place out of range", swap(L, "places=0-2,5,12"), "does not exist"),
        ("range out of range", swap(L, "places=0-2,11-12"), "does not exist"),
        ("a place twice", swap(L, "places=0-2,5,5"), "not in order"),
        ("a place twice, ranges", swap(L, "places=0-2,2-3"), "not in order"),
        ("not in order", swap(L, "places=5,0-2,9"), "not in order"),
        ("ranges not joined", swap(L, "places=0-1,2,5,9"), "not in order"),
        ("range backwards", swap(L, "places=2-0,5,9"), "the range"),
        ("range of one", swap(L, "places=0-2,5-5,9"), "the range"),
        ("empty part", swap(L, "places=0-2,5,9,"), "not a whole number"),
        ("minus", swap(L, "places=-1,0-2,5"), "not a whole number"),
        ("leading zero", swap(L, "places=0-2,05,9"), "not a whole number"),
        ("plus", swap(L, "places=0-2,+5,9"), "not a whole number"),
        ("other digits", swap(L, "places=0-2,\u0665,9"), "ASCII"),
        ("one place too few in the list", swap(L, "places=0-2,5"), "the list has 4"),
        ("one place too many in the list", swap(L, "places=0-2,5,9,11"), "the list has 6"),
        ("all, but five kept", swap(L, "places=all"), "places=all"),
        ("empty list", swap(L, "places="), "wanted places="),
        ("a list where all are kept", swap("kept=9 places=all", "kept=9 places=0-8"), "not `all`"),
        ("K smaller than the list", swap("K=12 N=5 J=12", "K=4 N=5 J=4"), "smaller than the number"),
        ("K not above the largest place", swap("K=12 N=5 J=12", "K=9 N=5 J=9"), "does not exist"),
        ("K larger, J not", swap("K=12 N=5", "K=13 N=5"), "does not fit K"),
        ("J larger than K", swap("J=12", "J=13"), "does not fit K"),
        ("J = places kept", swap("J=12", "J=5"), "does not fit K"),
        ("J of a complex call for a real one", swap("J=12", "J=24"), "does not fit K"),
        ("J of a real call for a complex one", swap("J=26", "J=13"), "does not fit K"),
        ("real for complex", swap("type=complex", "type=real"), "does not fit K"),
        ("kept too large", swap("kept=5", "kept=6"), "the list has 5"),
        ("M too large", swap("M=6", "M=7"), "another size"),
        ("N too small", swap("N=5", "N=4"), "another size"),
        ("M and N exchanged", swap("M=6 K=12 N=5", "M=5 K=12 N=6"), "another size"),
        ("no rows", swap("M=6", "M=0"), "at least 1"),
        ("two pairs in mm", swap("op=mm type=real pairs=1", "op=mm type=real pairs=2"), "does not fit op"),
        ("mv with 5 columns", swap("op=mm", "op=mv"), "does not fit op"),
        ("unknown op", swap("op=mm", "op=gemm"), "op=gemm"),
        ("unknown type", swap("type=real", "type=half"), "type=half"),
        ("huge size", swap("M=6", "M=99999999999999999"), ""),
        ("a field missing", swap(" J=12", ""), "not as wanted"),
        ("fields exchanged", swap("K=12 N=5", "N=5 K=12"), "wanted K="),
        ("a field twice", swap("K=12", "K=12 K=12"), "not as wanted"),
        ("two spaces", swap(" J=12", "  J=12"), "not as wanted"),
        ("carriage return", swap("\n", "\r\n"), "other characters"),
        ("cut off", t -> chop(t), "cut off"),
        ("last line missing", t -> join(split(chop(t), '\n')[1:end-1], '\n') * "\n", "head.txt"),
        ("one more line", t -> t * "end calls=3 arrays=9\n", "not at its place"),
        ("number of calls", swap("end calls=3", "end calls=2"), "do not fit the last line"),
        ("a call left out", t -> join(filter(l -> !occursin(":724", l), split(t, '\n')), '\n'), "do not fit the last line"),
        ("a call left out, count too", t -> replace(join(filter(l -> !occursin(":724", l), split(t, '\n')), '\n'),
                                                    "calls=3" => "calls=2"), "no call uses"),
        ("a call twice", swap("line=" * CM * "724 n=1", "line=" * CM * "488 n=1"), "there twice"),
        ("n = 0", swap("n=1", "n=0"), "at least 1"),
        ("format 2", swap(FORMAT, "nsbn-cublas-2"), "unknown format"),
        ("unknown stage", swap("stage cell_models", "stage cells"), "unknown stage"),
        ("another bundle's head", swap("bundle b1", "bundle b2"), "belongs to the bundle"),
        ("offset", swap("id=d2 offset=240", "id=d2 offset=232"), "does not begin"),
        ("size of data.bin", t -> replace(t, r"data.bin bytes=\d+" => "data.bin bytes=8000"), "do not fill"),
        ("unknown array", swap("C=d9", "C=d10"), "no array"),
        ("id skipped", swap("id=d3", "id=d4"), "not the next one"),
        ("sum of an array", t -> replace(t, r"(id=d1 .*sha256=)(.)" => s -> s[1:end-1] * (s[end] == 'a' ? "b" : "a")), "another sum"),
        ("sum in capitals", t -> replace(t, r"(id=d1 .*sha256=)(\w+)" => s -> s[1:end-64] * uppercase(s[end-63:end])), "the sum of"),
        ("a line outside the table", swap(CM * "488", CM * "489"), ""),
        ("the line of another stage", swap(CM * "488", "holds/enclosures.py:58"), ""),
    ]
    w = Work()
    mktempdir() do top
        run_one(change; calls = [first_call, second, third], spoil = nothing, name = "b1") = begin
            out = mktempdir(top)
            write_bundle(out, name, "cell_models", "u", "p", calls; change, spoil)
            try
                check_bundle(w, joinpath(out, "queue", name))
            catch e
                sprint(showerror, e)
            end
        end
        r = run_one(identity)
        r isa Tuple && r[1] || push!(wrong, "the right head does not pass: $r")
        for (what, change, reason) in cases
            r = run_one(change)
            if r isa Tuple
                r[1] && push!(wrong, "wrong head, $what: PASSED")
                reason == "" || push!(wrong, "wrong head, $what: not refused, only failed")
            else
                (what == "huge size" || (reason != "" && occursin(reason, r))) || push!(wrong, "wrong head, $what: another reason: $r")
            end
        end
        # J above the page: no fault of the head, but a failed call
        big_ = made_call(rng, CM * "488", 1, "mm", false, 1, 1, 2501, 1; lossy = false)
        r = run_one(identity; calls = [big_])
        r isa Tuple && !r[1] && any(occursin("above the J of the page", l) for l in r[2]) || push!(wrong, "J above the page: $r")
        fits = made_call(rng, CM * "488", 1, "mm", false, 1, 1, 2500, 1; lossy = false)
        r = run_one(identity; calls = [fits])
        r isa Tuple && r[1] || push!(wrong, "J equal to that of the page does not pass: $r")
        # the allowance and the J of the page follow the line and the type. K = 1, factors 2^-540: the product 2^-1080
        # becomes C = 0 in doubles. That is within the bound only where the line has an allowance.
        for (stage, line, cplx, may) in (("cell_models", CM * "223", false, true), ("cell_models", CM * "488", false, false),
                                         ("cell_models", CM * "724", false, false), ("cell_models", CM * "362", false, true),
                                         ("holds", "holds/enclosures.py:304", false, false), ("holds", "holds/enclosures.py:304", true, true),
                                         ("holds", "holds/enclosures.py:331", false, false), ("holds", "holds/enclosures.py:331", true, true),
                                         ("holds", "holds/enclosures.py:332", true, false), ("holds", "holds/enclosures.py:710", false, true),
                                         ("bounds_second_model", "bounds/cell_polynomials.py:337", false, true),
                                         ("bounds_second_model", "bounds/second_model_suprema.py:500", false, false))
            x = cplx ? [exp2(-540), 0.0] : [exp2(-540)]
            out = mktempdir(top)
            write_bundle(out, "b1", stage, "u", "p", [(; line, n = 1, op = "mm", cplx, pairs = 1, M = 1, K = 1, N = 1,
                                                       J = length(x), kept = 1, places = "all", A = x, B = x .* 1.0, C = zeros(length(x)))])
            r = check_bundle(w, joinpath(out, "queue", "b1"))
            r[1] == may || push!(wrong, "the allowance at $line, complex $cplx: passed $(r[1]), wanted $may")
        end
        for (cplx, K, may) in ((false, 2500, true), (false, 2501, false), (true, 2500, true), (true, 2501, false))
            line = "bounds/second_model_suprema.py:366"
            n = cplx ? 2 : 1
            out = mktempdir(top)
            write_bundle(out, "b1", "bounds_second_model", "u", "p",
                         [(; line, n = 1, op = "dot", cplx, pairs = 1, M = 1, K, N = 1, J = n * K, kept = K, places = "all",
                           A = zeros(n * K), B = ones(n * K), C = zeros(n))])
            r = check_bundle(w, joinpath(out, "queue", "b1"))
            r[1] == may || push!(wrong, "line 366, complex $cplx, K=$K: passed $(r[1]), wanted $may")
        end
        # the bytes: one changed bit, one double more, one less, another file in the folder, places left out beside Inf
        file(f) = joinpath(f, "data.bin")
        flip(f) = (d = read(file(f)); d[end-3] ⊻= 0x10; write(file(f), d))
        for (what, spoil, reason) in (("a bit", flip, "another sum"),
                                      ("longer", f -> open(io -> write(io, 1.0), file(f), "a"), "another size"),
                                      ("shorter", f -> (d = read(file(f)); write(file(f), d[1:end-8])), "another size"),
                                      ("no data", f -> rm(file(f)), "other files"),
                                      ("another file", f -> write(joinpath(f, "x"), "x"), "other files"))
            r = run_one(identity; spoil)
            r isa String && occursin(reason, r) || push!(wrong, "data.bin, $what: $r")
        end
        A = copy(first_call.A); A[8] = NaN
        r = run_one(identity; calls = [merge(first_call, (; A))])
        r isa String && occursin("not finite", r) || push!(wrong, "places left out and a NaN: $r")
        # A and B exchanged (square, so the sizes fit): the head cannot show it, the numbers do
        square = made_call(rng, CM * "488", 1, "mm", false, 1, 8, 8, 8; lossy = false)
        r = run_one(swap("A=d1 B=d2", "A=d2 B=d1"); calls = [square])
        r isa Tuple && !r[1] || push!(wrong, "A and B exchanged: $r")
        # one planted number in each call, at the first and the last place
        for q in 1:3, last_ in (false, true)
            calls = Any[first_call, second, third]
            c = calls[q]
            args = q == 1 ? (CM * "488", 1, "mm", false, 1, 6, 12, 5) : q == 2 ? (CM * "724", 1, "mm", false, 1, 4, 9, 3) :
                   (CM * "573", 1, "bmm", true, 2, 3, 13, 4)     # (at line 362 nothing is asked)
            calls[q] = made_call(rng, args...; keep = q == 1 ? [0, 1, 2, 5, 9] : nothing, plant = last_ ? length(c.C) : 1,
                                 lossy = q == 3)
            r = run_one(identity; calls)
            r isa Tuple && !r[1] && any(occursin("failed=1 ", l) for l in r[2]) || push!(wrong, "a planted number in call $q: $r")
        end
        println("  the right head passes; $(length(cases)) wrong heads, 5 changes of the data, NaN beside places left out, " *
                "A and B exchanged, 6 planted numbers: none passes; the allowance at 12 lines and types, the J of the page at 4")
    end
    free!(w)
end

"8. The queue: good, bad, split; a dead job, a checker that died after its result, damage; what the summary says."
function test_files(wrong)
    rng = Xoshiro(8)
    lines = ((CM * "223", "mm", false, 1, 5, 40, 4, nothing), (CM * "362", "bmm", true, 2, 3, 13, 4, nothing),
             (CM * "724", "mm", false, 1, 30, 50, 3, [3, 4, 17, 49]), (CM * "573", "mm", false, 1, 7, 9, 3, nothing))
    lossy_(line) = !occursin("724", line)
    good_calls = [made_call(rng, l[1:1]..., 1, l[2:7]...; keep = l[8], lossy = lossy_(l[1])) for l in lines]
    counts = [c.line => (1, length(c.C)) for c in good_calls]
    fill_out(out; calls = good_calls, counts = counts, options...) = begin
        b = [n => write_bundle(out, n, "cell_models", "u", "p0", calls[r]) for (n, r) in (("p0_b1", 1:2), ("p0_b2", 3:4))]
        write_piece(out, "p0", "cell_models", "u", b, counts; options...)
        out
    end
    expect = Dict("cell_models" => 1)
    mktempdir() do top
        fresh() = mktempdir(top)
        run_(out; mode...) = quiet(() -> (check_dir(out; mode...), final_report(out, expect)))
        for (method, product) in ((:auto, :whole), (:auto, :arb), (:dot, PRODUCT), (:mat, PRODUCT), (:cut, :whole), (:long, :arb))
            out = fill_out(fresh())
            ((code, ok), text) = run_(out; method, cut = Cut(2048, 16384, 250, 2^21, product))
            code == 0 && ok && isempty(readdir(joinpath(out, "queue"))) && occursin("ARB CHECK PASSED for cell_models 1 of 91", text) ||
                push!(wrong, "good did not pass with $method: $code $ok\n$text")
            all(f -> occursin(" product=$product\n", read(f, String)), readdir(joinpath(out, "results"); join = true)) ||
                push!(wrong, "a result does not name its product, $product")
        end
        # one planted number
        bad = copy(good_calls)
        bad[3] = made_call(rng, lines[3][1], 1, lines[3][2:7]...; keep = lines[3][8], lossy = false, plant = 90)
        out = fill_out(fresh(); calls = bad)
        ((code, ok), _) = run_(out)
        code == 1 && !ok && readdir(joinpath(out, "failed")) == ["p0_b2"] || push!(wrong, "bad: $code $ok")
        # two executions, each with half of the calls
        out = fresh()
        for (p, r) in (("p1", 1:2), ("p2", 3:4))
            b = write_bundle(out, p * "_b1", "cell_models", "u", p, good_calls[r])
            write_piece(out, p, "cell_models", "u", [p * "_b1" => b], counts)
        end
        ((code, ok), _) = run_(out)
        code == 0 && !ok || push!(wrong, "two halves of two executions passed together")
        # the summary: every one of these must not pass
        not_passed(what, out; code_wanted = nothing) = begin
            ((code, ok), text) = run_(out)
            !ok && !occursin("ARB CHECK PASSED", text) || push!(wrong, "summary: $what passed")
            code_wanted === nothing || code == code_wanted || push!(wrong, "$what: exit $code, wanted $code_wanted")
        end
        not_passed("a memory error", fill_out(fresh(); sound = "memory mode=Enabled errors=1"))
        not_passed("a piece that is not clean", fill_out(fresh(); clean = 0))
        not_passed("a wrong count of numbers", fill_out(fresh(); counts = [counts[1:3]; counts[4][1] => (1, counts[4][2][2] + 1)]))
        not_passed("a call more in the piece", fill_out(fresh(); counts = [counts[1:3]; counts[4][1] => (2, counts[4][2][2])]))
        not_passed("a line the piece does not know", fill_out(fresh(); counts = counts[1:3]))
        out = fill_out(fresh()); rm(joinpath(out, "queue", "p0_b2"); recursive = true)
        not_passed("a missing bundle", out)
        out = fill_out(fresh()); rm(joinpath(out, "pieces"); recursive = true)
        not_passed("no piece record", out)
        out = fill_out(fresh()); f = joinpath(out, "queue", "p0_b1", "data.bin"); d = read(f); d[1] ⊻= 0x01; write(f, d)
        not_passed("a changed byte", out; code_wanted = 1)
        isfile(joinpath(out, "errors", "p0_b1.txt")) && isdir(joinpath(out, "queue", "p0_b1")) && !isdir(joinpath(out, "claims", "p0_b1")) ||
            push!(wrong, "a damaged bundle must stay in the queue, free, with a word in errors")
        out = fill_out(fresh()); quiet(() -> check_dir(out))
        for (what, a, b) in (("a FAIL in the result", "status=PASS", "status=FAIL"), ("a result of another head", "head_sha256=", "head_sha256=0"),
                             ("a failed number under a PASS", r"passed=(\d+)(.*)failed=0" => s"passed=\1\2failed=1", ""),
                             ("a result of format 2", FORMAT, "nsbn-cublas-2"), ("a result of another piece", "piece p0", "piece p9"),
                             ("another version", "made script=", "made script=0"))
            copy_ = joinpath(fresh(), "o"); cp(out, copy_)
            f = joinpath(copy_, "results", "p0_b1.txt")
            t = read(f, String)
            write(f, a isa Pair ? replace(t, a) : replace(t, a => b))
            read(f, String) == t && push!(wrong, "the test itself: nothing was changed for: $what")
            (ok, _) = quiet(() -> final_report(copy_, expect))
            ok && push!(wrong, "summary: $what passed")
        end
        # changes in EVERY file of a folder, and lines added to a piece record
        for (what, folder, change) in
                (("no result says by which checker", "results", r"made [^\n]*\n" => ""),
                 ("all results of another version", "results", "made script=" => "made script=0"),
                 ("all results of another FLINT", "results", "flint_jll=" => "flint_jll=9"),
                 ("a J above the page under a PASS", "results", "J=50 K=50 " => "J=9000 K=9000 "),
                 ("a problem line beside clean", "pieces", "clean 1" => "problem x\nclean 1"),
                 ("a call said not exported", "pieces", "clean 1" => "notexported line=x calls=1 reason=x\nclean 1"),
                 ("a program that is not known", "pieces", "package p" => "package not_read"))
            copy_ = joinpath(fresh(), "o"); cp(out, copy_)
            changed = 0
            for f in readdir(joinpath(copy_, folder); join = true)
                t = read(f, String)
                write(f, replace(t, change))
                changed += read(f, String) != t
            end
            changed > 0 || push!(wrong, "the test itself: nothing was changed for: $what")
            (ok, _) = quiet(() -> final_report(copy_, expect))
            ok && push!(wrong, "summary: $what passed")
        end
        # a piece that is not whole does not stop a later whole execution of the unit
        copy_ = joinpath(fresh(), "o"); cp(out, copy_)
        record = read(joinpath(copy_, "pieces", "p0.txt"), String)
        write(joinpath(copy_, "pieces", "p9.txt"),
              replace(replace(record, "piece p0" => "piece p9", r"bundle name=[^\n]*\n" => ""),
                      "clean 1" => "notexported line=x calls=1 reason=disk_limit\nclean 1"))
        (ok, text) = quiet(() -> final_report(copy_, expect))
        ok || push!(wrong, "summary: an earlier piece that is not whole stops a later whole one\n$text")
        record = read(joinpath(copy_, "pieces", "p9.txt"), String)
        write(joinpath(copy_, "pieces", "p9.txt"), replace(record, "clean 1" => "problem x\nclean 1"))
        (ok, _) = quiet(() -> final_report(copy_, expect))
        ok && push!(wrong, "summary: a clean piece with a problem line, beside a whole one, passed")
        (ok, _) = quiet(() -> final_report(out, expect))
        ok || push!(wrong, "summary: the unchanged results do not pass")
        (ok, _) = quiet(() -> final_report(out, Dict("cell_models" => 2)))
        ok && push!(wrong, "summary: one unit passed where two were expected")
        (ok, _) = quiet(() -> final_report(out, Dict{String,Int}()))
        ok && push!(wrong, "summary: passed though nothing was expected")
        for (before, ok, stays) in ((nothing, true, false), (nothing, false, false), (("PASS", "x"), true, true),
                                    (("PASS", "x"), false, false), (("FAIL", "x"), true, true), (("FAIL", "x"), false, true))
            keeps_other(before, ok) == stays || push!(wrong, "another result $before, here ok=$ok: kept $(!stays)")
        end
        # restarts: a claim of a dead job; a result whose bundle was not deleted; an unfinished bundle
        out = fill_out(fresh())
        mkpath(joinpath(out, "claims", "p0_b1")); write(joinpath(out, "claims", "p0_b1", "owner"), "dead.1")
        mkpath(joinpath(out, "queue", "p0_b9.tmp"))
        ((code, ok), _) = run_(out)
        code == 3 && !ok && readdir(joinpath(out, "queue")) == ["p0_b1", "p0_b9.tmp"] || push!(wrong, "a claim of another job: $code $ok")
        ((code, ok), _) = run_(out; reclaim = ["dead.2"])
        code == 3 && !ok || push!(wrong, "a claim of a job that was not named was taken")
        ((code, ok), _) = run_(out; reclaim = ["dead.1"])
        code == 0 && ok || push!(wrong, "the claim of a dead job was not taken over: $code $ok")
        out = fill_out(fresh())
        quiet(() -> check_dir(out; keep = true))
        length(readdir(joinpath(out, "queue"))) == 2 || push!(wrong, "--keep did not keep")
        before = read(joinpath(out, "results", "p0_b1.txt"), String)
        ((code, ok), _) = run_(out)
        code == 3 && ok && isempty(readdir(joinpath(out, "queue"))) && read(joinpath(out, "results", "p0_b1.txt"), String) == before ||
            push!(wrong, "a second start after all results are there: $code $ok")
        println("  good (6 ways), bad, split; 14 kinds of damage in files, records and results; 5 cases of restart")
    end
end

"9. Large calls as at bounds 500 and holds 741, written to a file and read in place: planted numbers at the first and
the last place and at both sides of every cut of the columns; the memory of the process."
function test_large(wrong)
    rng = Xoshiro(9)
    before = Sys.maxrss()
    mktempdir() do top
        for (line, M, K, N, stage) in (("bounds/second_model_suprema.py:500", 20, 10, 600_000, "bounds_second_model"),
                                       ("holds/enclosures.py:741", 48, 60_000, 48, "holds"),
                                       ("holds/enclosures.py:692", 300, 121, 9000, "holds"))
            A, B = randn(rng, K, M), randn(rng, N, K)
            C = B * A                                            # N x M, column-major = M x N, row-major
            cols = N <= 48 ? [1, N] : unique(vcat(([first(r), last(r)] for r in pieces(N, 2048))...))
            planted = Set{Int}()
            for j in cols
                i = rand(rng, 1:M)
                x, y = A[:, i], [B[j, k] for k in 1:K]
                S = sum(abs.(x .* y))
                C[j, i] += 2.5 * (K + 0.05) * 2.0^-53 * S        # an error of at least 1.5 bounds
                push!(planted, (i - 1) * N + j)
            end
            path = joinpath(top, "data.bin")
            open(io -> (write(io, A); write(io, B); write(io, C)), path, "w")
            total = length(A) + length(B) + length(C)
            A = B = C = zeros(0, 0)
            GC.gc()
            D = map_doubles(path, 8 * total)
            codes = fill(Int8(-1), M * N)
            w = Work()
            c = (M + N) * K + 1
            row = rowof(stage, line)
            t0 = time()
            t, _ = check_call(w, D, 1, M * K + 1, c, false, 1, M, K, K, N, row[5] == "loss"; tag = 1, record = (first = c, codes = codes))
            seconds = time() - t0
            Set(findall(==(FAIL), codes)) == planted && t.failed == length(planted) ||
                push!(wrong, "large $line: $(t.failed) failed, $(length(planted)) were planted")
            @printf("  %s: %d x %d x %d, %d numbers planted, all found and no other; %.1f s, %.1f ns for a product; by dots %d of %d; memory so far %.2f GB, data.bin %.2f GB\n",
                    line, M, K, N, length(planted), seconds, 1e9 * seconds / (M * K * N), w.by[2], M * N, Sys.maxrss() / 1e9, 8total / 1e9)
            free!(w)
            unmap!(D)
        end
    end
    @printf("  largest memory of the process before %.2f GB, after %.2f GB\n", before / 1e9, Sys.maxrss() / 1e9)
end

"10. The SHA-256 of libcrypto against the package, on doubles read in place."
function test_sums(wrong)
    fast = find_fast_sha!()
    println("  SHA-256 by ", fast ? "libcrypto" : "the package SHA: SLOW, libcrypto was not found or does not agree")
    D = randn(Xoshiro(10), 2^21)
    for r in (1:1, 2:9, 1:2^21, 7:100_006)
        sum_of_doubles(D, r) == bytes2hex(sha256(reinterpret(UInt8, D[r]))) || push!(wrong, "SHA-256 of $r")
    end
    t = @elapsed sum_of_doubles(D, 1:2^21)
    @printf("  %.2f GB/s\n", 8 * 2^21 / 1e9 / t)
end

"The files that the exporter's own test writes in format 3: folders good, bad and split."
function test_sample(wrong, sample)
    mktempdir() do top
        for (kind, code_wanted, wanted) in (("good", 0, true), ("bad", 1, false), ("split", 0, false)), method in (:auto, :mat)
            out = joinpath(top, "$kind$method")
            cp(joinpath(sample, kind), out)
            ((code, ok), text) = quiet(() -> (check_dir(out; method), final_report(out, Dict("cell_models" => 1))))
            code == code_wanted && ok == wanted || push!(wrong, "sample $kind with $method: exit $code, passed $ok\n$text")
        end
    end
    println("  sample $sample: good, bad and split, each by two ways")
end

const TESTS = [("edges-dot", w -> test_edges(w, :dot)), ("edges-mat", w -> test_edges(w, :mat)),
               ("edges-cut", w -> test_edges(w, :cut, :whole)), ("edges-long", w -> test_edges(w, :long, :whole)),
               ("edges-cut-arb", w -> test_edges(w, :cut, :arb)), ("edges-long-arb", w -> test_edges(w, :long, :arb)),
               ("whole", test_whole), ("cuts", both(test_cuts)),
               ("blocks", both(w -> test_blocks(w, 1))), ("blocks-long", both(w -> test_blocks(w, 2))),
               ("single", both(test_single)), ("fine", both(test_fine)),
               ("zero", both(test_zero)), ("notfinite", both(test_notfinite)), ("heads", test_heads), ("files", test_files),
               ("large", test_large), ("sums", test_sums)]

function selftest(names)
    if names == "list"
        println(join(first.(TESTS), "\n"))
        return true
    end
    started = time()
    wrong = String[]
    println("self-test: FLINT through Arblib, sizeof(arb_struct) = $(sizeof(ArbS)), $(made())")
    sizeof(ArbS) == BALL && sizeof(Arblib.mag_struct) == 16 || push!(wrong, "the numbers of FLINT have another size")
    find_fast_sha!()
    list = names == "all" ? first.(TESTS) : String.(split(names, ','))
    isempty(list) && push!(wrong, "no part of the self-test was named")
    for name in list
        t0, n0, w0 = time(), copy(SEEN), length(wrong)
        if startswith(name, "sample=")
            test_sample(wrong, name[8:end])
        else
            k = findfirst(t -> t[1] == name, TESTS)
            k === nothing && (push!(wrong, "there is no part $name"); continue)
            TESTS[k][2](wrong)
        end
        n = SEEN .- n0
        sum(n) > 0 && min(n...) == 0 && push!(wrong, "$name: the cases do not have both verdicts")
        @printf("PART %s: %s; %d numbers within the bound and %d outside compared with exact whole numbers; %.1f s\n", name,
                length(wrong) == w0 ? "as wanted" : "$(length(wrong) - w0) NOT AS WANTED", n[1], n[2], time() - t0)
        flush(stdout)
    end
    foreach(w -> println("NOT AS WANTED: ", w), first(wrong, 30))
    @printf("%.1f s, largest memory %.2f GB\n", time() - started, Sys.maxrss() / 1e9)
    println(isempty(wrong) ? "SELFTEST ALL AS WANTED: $(join(list, ", "))" : "SELFTEST: $(length(wrong)) NOT AS WANTED")
    return isempty(wrong)
end

# -------------------------------------------------------------------------------------------------- command line
const USAGE = "usage: selftest PART | check OUT [options] | summary OUT --expect stage=units,...   (see the head of the file)"

"The options after the folder: each must be known, and have a value if it wants one."
function options(args, with_value, alone)
    found = Dict{String,String}()
    k = 1
    while k <= length(args)
        name = args[k]
        haskey(found, name) && error("the option $name is there twice")
        if name in alone
            found[name] = "yes"
        elseif name in with_value && k < length(args)
            k += 1
            found[name] = args[k]
        else
            error("unknown option, or no value for it: $name")
        end
        k += 1
    end
    return found
end

function main(args)
    length(args) >= 2 || (println(USAGE); return 2)
    command, folder = args[1], args[2]
    try
        if command == "selftest"
            length(args) == 2 || (println(USAGE); return 2)
        elseif command == "check"
            o = options(args[3:end], ("--job", "--idle-minutes", "--reclaim", "--method", "--columns", "--inner", "--rows",
                                      "--balls", "--product"), ("--keep",))
            number(name, default) = (v = parse(Int, get(o, name, string(default))); v >= 1 || error("$name $v"); v)
            method = Symbol(get(o, "--method", "auto"))
            method in (:auto, WAYS...) || error("--method $method")
            product = Symbol(get(o, "--product", string(CUT.product)))
            product in (:whole, :arb) || error("--product $product")
            cut = Cut(number("--columns", CUT.columns), number("--inner", CUT.inner), number("--rows", CUT.rows),
                      number("--balls", CUT.balls), product)
            idle = parse(Float64, get(o, "--idle-minutes", "0"))
            reclaim = String.(split(get(o, "--reclaim", ""), ','; keepempty = false))
            job = get(o, "--job", "$(gethostname()).$(getpid())")
            return check_dir(folder; method, cut, keep = haskey(o, "--keep"), reclaim, job, idle_minutes = idle)
        elseif command == "summary"
            o = options(args[3:end], ("--expect",), ())
            expect = Dict{String,Int}()
            for item in split(get(o, "--expect", ""), ','; keepempty = false)
                stage, n = split(item, '=')
                expect[String(stage)] = parse(Int, n)
            end
            return final_report(folder, expect) ? 0 : 1
        else
            println(USAGE)
            return 2
        end
    catch e
        e isa ErrorException || e isa ArgumentError || rethrow()
        println("ERROR: ", first(split(sprint(showerror, e), '\n')))
        return command == "check" ? 1 : 2
    end
    return selftest(folder) ? 0 : 1
end

end # module

if abspath(PROGRAM_FILE) == @__FILE__
    exit(CublasArb.main(ARGS))
end
