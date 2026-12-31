import Audit.cells.BandTerms

/-!
# `Closings.ports_times` with the running column offset

Page: `band_closing.md`, section `Closings.ports_times`. `BandTerms.lean` takes the matrix `A` as one block of columns
for each mode. Here `A` is one matrix, and each batch cuts its columns by the running offset, as lines 540-545 do.
-/

open NSOrbit NSOrbit.KitFloat Common Assume arith.backends
open scoped Matrix

namespace cells.band_closing

variable [BandCalls]

/-- The `n` columns of `A` from `o` on (`slice(offset, offset + k)`). A place beyond the last column is the zero ball;
the proof shows that no such place is taken. -/
noncomputable def sliceCols {R K : ℕ} (A : BallMat .complex R K) (o n : ℕ) : BallMat .complex R n :=
  fun r c => if h : o + c.val < K then A r ⟨o + c.val, h⟩ else zeroBall

/-- One batch, lines 537-545: the state is the offset, the product so far and the report. -/
noncomputable def portsStepSliced (M : ArithModel) {R p m : ℕ} {w : Fin m → ℕ} (step : ℕ)
    (A : BallMat .complex R (∑ a, w a)) (W : ∀ a, Option (BallMat .complex (w a) p))
    (s : ℕ × Option (BallMat .complex R p) × Bool) (t : ℕ) : Prog (ℕ × Option (BallMat .complex R p) × Bool) :=
  calls.mm (k := .complex) (sliceCols A s.1 (∑ i, w (portsBatch step t i)))
      (joinRows fun i => portBlock W (portsBatch step t i)) >>= fun x =>
    pure (s.1 + ∑ i, w (portsBatch step t i), some (match s.2.1 with
      | none => x.1
      | some P => addBalls M P x.1), s.2.2 || x.2)

/-- `ports_times`, lines 532-546, with the offset: the product and the report. -/
noncomputable def Closings.ports_times_sliced (M : ArithModel) {R p m : ℕ} {w : Fin m → ℕ} (step : ℕ)
    (A : BallMat .complex R (∑ a, w a)) (W : ∀ a, Option (BallMat .complex (w a) p)) :
    Prog (Option (BallMat .complex R p) × Bool) :=
  (List.range ((m + step - 1) / step)).foldlM (portsStepSliced M step A W) (0, none, false) >>= fun s => pure s.2

/-- The columns of the mode `a` in a matrix whose columns are those of all modes in order. -/
def modeCols {β : Type} {R m : ℕ} {w : Fin m → ℕ} (A : Fin R → Fin (∑ a, w a) → β) (a : Fin m) :
    Fin R → Fin (w a) → β :=
  fun r c => A r (finSigmaFinEquiv ⟨a, c⟩)

/-- The number of columns of the modes before `n`. -/
private def before {m : ℕ} (w : Fin m → ℕ) (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, if h : j < m then w ⟨j, h⟩ else 0

private lemma before_fin {m : ℕ} (w : Fin m → ℕ) {n : ℕ} (h : n ≤ m) :
    ∑ j : Fin n, w (Fin.castLE h j) = before w n := by
  rw [before, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos (lt_of_lt_of_le j.isLt h)]
  rfl

private lemma before_all {m : ℕ} (w : Fin m → ℕ) : before w m = ∑ a, w a := by
  rw [← before_fin w le_rfl]; simp

private lemma before_mono {m : ℕ} (w : Fin m → ℕ) {n n' : ℕ} (h : n ≤ n') : before w n ≤ before w n' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- The place of column `d` of the `i`-th mode of the batch that starts at mode `b`. -/
private lemma place {m k b : ℕ} (w : Fin m → ℕ) (h : b + k ≤ m) (e : Fin k → Fin m) (he : ∀ i, (e i).val = b + i.val)
    (i : Fin k) (d : Fin (w (e i))) :
    before w b + (finSigmaFinEquiv (m := k) (n := fun i => w (e i)) ⟨i, d⟩).val =
      (finSigmaFinEquiv (m := m) (n := w) ⟨e i, d⟩).val := by
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  dsimp only
  have hb : (e i).val ≤ m := (e i).isLt.le
  rw [before_fin w hb, ← add_assoc]
  congr 1
  have hi : i.val ≤ k := i.isLt.le
  have inner : ∑ j : Fin i.val, w (e (Fin.castLE hi j)) =
      ∑ j ∈ Finset.range i.val, if h : b + j < m then w ⟨b + j, h⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : b + j.val < m := by have := j.isLt; have := i.isLt; omega
    rw [dif_pos hj]
    exact congrArg w (Fin.ext (by rw [he]; rfl))
  rw [inner, he]
  exact (Finset.sum_range_add (fun j => if h : j < m then w ⟨j, h⟩ else 0) b i.val).symm

/-- A batch cut at the right offset is the joined columns of its modes. -/
private lemma slice_eq_join {R m step t : ℕ} {w : Fin m → ℕ} (A : BallMat .complex R (∑ a, w a)) (small : t * step < m) :
    sliceCols A (before w (t * step)) (∑ i, w (portsBatch (m := m) step t i)) =
      joinCols fun i => modeCols A (portsBatch step t i) := by
  funext r c
  obtain ⟨⟨i, d⟩, rfl⟩ := (finSigmaFinEquiv (m := min step (m - t * step))
    (n := fun i => w (portsBatch step t i))).surjective c
  have h : t * step + min step (m - t * step) ≤ m := by omega
  have e := place w h (portsBatch step t) (fun _ => rfl) i d
  have lt : before w (t * step) +
      (finSigmaFinEquiv (n := fun i => w (portsBatch step t i)) ⟨i, d⟩).val < ∑ a, w a := by
    rw [e]; exact Fin.isLt _
  unfold sliceCols joinCols modeCols
  rw [dif_pos lt, Equiv.symm_apply_apply]
  exact congrArg (A r) (Fin.ext e)

/-- One more step at the end of a run of a fold. -/
private lemma foldlM_snoc {σ α : Type} {f : σ → α → Prog σ} (l : List α) (x : α) (s : σ) {r r' : σ}
    (h : r ∈ l.foldlM f s) (h' : r' ∈ f r x) : r' ∈ (l ++ [x]).foldlM f s := by
  induction l generalizing s with
  | nil =>
    rw [List.foldlM_nil, Prog.mem_pure] at h
    subst h
    rw [List.nil_append, List.foldlM_cons]
    exact Prog.mem_bind.2 ⟨r', h', by rw [List.foldlM_nil]; exact Prog.mem_pure.2 rfl⟩
  | cons a l ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨s', hs', h⟩ := Prog.mem_bind.1 h
    rw [List.cons_append, List.foldlM_cons]
    exact Prog.mem_bind.2 ⟨s', hs', ih s' h⟩

/-- **`ports_times` with the offset.** `A` encloses `X` (all its columns), the filled port data enclose `Y a`, a mode
without port data counts as 0. If no product reports a fault, the result encloses `X` times the `Y a` put below each
other; there is a result if there is a mode, and none else. -/
theorem Closings.ports_times.contract_sliced (M : ArithModel) {R p m : ℕ} {w : Fin m → ℕ} (step : ℕ)
    (A : BallMat .complex R (∑ a, w a)) (W : ∀ a, Option (BallMat .complex (w a) p))
    (X : Matrix (Fin R) (Fin (∑ a, w a)) ℂ) (Y : ∀ a, Matrix (Fin (w a)) (Fin p) ℂ)
    (hstep : 0 < step) (hA : EnclosesMat A X) (hW : ∀ a B, W a = some B → EnclosesMat B (Y a))
    (h0 : ∀ a, W a = none → Y a = 0) :
    ∀ out ∈ Closings.ports_times_sliced M step A W, out.2 = false →
      (0 < m → ∃ P, out.1 = some P) ∧
      (∀ P, out.1 = some P → EnclosesMat P (X * Matrix.of (joinRows fun a => Y a))) ∧ (m = 0 → out.1 = none) := by
  intro out hout hf
  obtain ⟨s, hs, hp⟩ := Prog.mem_bind.1 hout
  rw [Prog.mem_pure] at hp
  -- the run with the offset is a run of the definition that takes the columns mode by mode
  have inv : s.1 = before w (min ((List.range ((m + step - 1) / step)).length * step) m) ∧
      s.2 ∈ (List.range ((m + step - 1) / step)).foldlM (portsStep M step (modeCols A) W) (none, false) := by
    refine Prog.foldlM_inv (fun l (s : ℕ × Option (BallMat .complex R p) × Bool) =>
      s.1 = before w (min (l.length * step) m) ∧
        (l = List.range l.length → l.length ≤ (m + step - 1) / step →
          s.2 ∈ l.foldlM (portsStep M step (modeCols A) W) (none, false))) _ _ _
      (fun l₁ x l₂ t t' hl ih ht => ?_) ⟨by simp [before], fun _ _ => by rw [List.foldlM_nil]; exact Prog.mem_pure.2 rfl⟩ hs |> fun h =>
        ⟨h.1, h.2 (by rw [List.length_range]) (by rw [List.length_range])⟩
    have len := congrArg List.length hl
    simp only [List.length_range, List.length_append, List.length_cons] at len
    have lt : l₁.length < (m + step - 1) / step := by omega
    have pre : l₁ = List.range l₁.length := by
      have h1 := congrArg (List.take l₁.length) hl
      rw [List.take_left, List.take_range, min_eq_left lt.le] at h1
      exact h1.symm
    have hx : x = l₁.length := by
      have e := congrArg (fun l => l[l₁.length]?) hl
      simp only [List.getElem?_range lt, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at e
      exact e.symm
    subst hx
    have small : l₁.length * step < m := by
      have h1 := (Nat.le_div_iff_mul_le hstep).1 (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at h1
      omega
    obtain ⟨y, hy, ht⟩ := Prog.mem_bind.1 ht
    rw [Prog.mem_pure] at ht
    have off : t.1 = before w (l₁.length * step) := by rw [ih.1, min_eq_left small.le]
    have width : ∑ i, w (portsBatch (m := m) step l₁.length i) =
        ∑ j ∈ Finset.range (min step (m - l₁.length * step)),
          (if h : l₁.length * step + j < m then w ⟨l₁.length * step + j, h⟩ else 0) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : l₁.length * step + i.val < m := by have := i.isLt; omega
      rw [dif_pos hi]; rfl
    have next : min ((l₁.length + 1) * step) m = l₁.length * step + min step (m - l₁.length * step) := by
      rw [Nat.succ_mul]; omega
    have len' : (l₁ ++ [l₁.length]).length = l₁.length + 1 := by simp
    refine ⟨?_, fun _ _ => ?_⟩
    · rw [ht, len', next]
      change t.1 + _ = _
      rw [off, width]
      exact (Finset.sum_range_add _ _ _).symm
    · refine foldlM_snoc _ _ _ (ih.2 pre lt.le) (Prog.mem_bind.2 ⟨y, ?_, ?_⟩)
      · rw [off, slice_eq_join A small] at hy
        exact hy
      · rw [Prog.mem_pure, ht]
        rfl
  have run : out ∈ Closings.ports_times M step (modeCols A) W := hp ▸ inv.2
  have blocks : ∀ a, EnclosesMat (modeCols A a) (fun r c => X r (finSigmaFinEquiv ⟨a, c⟩)) :=
    fun a r c => hA r _
  obtain ⟨c1, c2, c3⟩ := Closings.ports_times.contract M step (modeCols A) W
    (fun a r c => X r (finSigmaFinEquiv ⟨a, c⟩)) Y hstep blocks hW h0 out run hf
  refine ⟨c1, fun P hP => ?_, c3⟩
  have e : (∑ a, (Matrix.of fun r c => X r (finSigmaFinEquiv ⟨a, c⟩)) * Y a) = X * Matrix.of (joinRows fun a => Y a) := by
    rw [← join_mul]
    congr 1
    funext r c
    change X r (finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm c).1, (finSigmaFinEquiv.symm c).2⟩) = X r c
    rw [Sigma.eta, Equiv.apply_symm_apply]
  rw [← e]
  exact c2 P hP

/-- There is a run without a report, for any products with the properties that the pages conclude. -/
theorem Closings.ports_times_sliced.exists_result [BandCalls.Total] (M : ArithModel) {R p m : ℕ} {w : Fin m → ℕ}
    (step : ℕ) (A : BallMat .complex R (∑ a, w a)) (W : ∀ a, Option (BallMat .complex (w a) p)) :
    ∃ out, out ∈ Closings.ports_times_sliced M step A W ∧ out.2 = false := by
  have h : ∀ (l : List ℕ) (s : ℕ × Option (BallMat .complex R p) × Bool), s.2.2 = false →
      ∃ r, r ∈ l.foldlM (portsStepSliced M step A W) s ∧ r.2.2 = false := by
    intro l
    induction l with
    | nil => exact fun s hs => ⟨s, rfl, hs⟩
    | cons t l ih =>
      intro s hs
      obtain ⟨P, hP⟩ := BandCalls.Total.mm (k := .complex) (sliceCols A s.1 (∑ i, w (portsBatch step t i)))
        (joinRows fun i => portBlock W (portsBatch step t i))
      obtain ⟨r, hr, hf⟩ := ih (s.1 + ∑ i, w (portsBatch step t i), some (match s.2.1 with
        | none => P
        | some Q => addBalls M Q P), false) rfl
      refine ⟨r, ?_, hf⟩
      rw [List.foldlM_cons]
      exact Prog.mem_bind.2 ⟨_, Prog.mem_bind.2 ⟨(P, false), hP, by rw [Prog.mem_pure, hs]; rfl⟩, hr⟩
  obtain ⟨r, hr, hf⟩ := h (List.range ((m + step - 1) / step)) (0, none, false) rfl
  exact ⟨r.2, Prog.mem_bind.2 ⟨r, hr, rfl⟩, hf⟩

end cells.band_closing

#print axioms cells.band_closing.Closings.ports_times.contract_sliced
#print axioms cells.band_closing.Closings.ports_times_sliced.exists_result
