import CannasHarness.Chapter30ActualSignedTopClockHessian

/-! Exchange of the two literal removed slots proves true mixed
symmetry; the two-slot calibration retains both assignments. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 550000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function
open scoped BigOperators

private theorem book_sum_ordered_distinct_swap {n : ℕ} {X : Type*} [AddCommMonoid X]
    (g : Fin n → Fin n → X) :
    (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, g i j) =
      ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, g j i := by
  classical
  have hFilter (k : Fin n → Fin n → X) :
      (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, k i j) =
        ∑ i : Fin n, ∑ j : Fin n, if j ≠ i then k i j else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.filter_ne',Finset.sum_filter]
  rw [hFilter g,hFilter (fun i j => g j i),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i=j
  · subst j; simp
  · simp [h,Ne.symm h]

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "Y" => (J → ℝ)
local notation "A₂" => (H [⋀^Fin 2]→L[ℝ] ℝ)

/-- Symmetry of the actual bilinear Hessian holds in its
continuous alternating tensor codomain. -/
theorem book_actual_signed_top_clock_hessian_symmetric {n : ℕ}
    (B : Option J → A₂) (x u v : Y) :
    bookActualSignedTopClockHessian (n:=n) B x u v =
      bookActualSignedTopClockHessian (n:=n) B x v u := by
  rw [book_actual_signed_top_clock_hessian_apply,book_actual_signed_top_clock_hessian_apply]
  apply Finset.sum_congr rfl
  intro f _
  let g (i j : Fin n) :=
    ((∏ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, bookTopClockWeight x (f k)) *
      bookActualTopClockWeightDerivative (f j) u * bookActualTopClockWeightDerivative (f i) v) •
        bookActualMixedNormalizedTopExterior (fun k => B (f k))
  calc
    _ = ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, g j i :=
      book_sum_ordered_distinct_swap g
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [g]
      rw [show ((Finset.univ : Finset (Fin n)).erase j).erase i =
        ((Finset.univ : Finset (Fin n)).erase i).erase j from Finset.erase_right_comm]
      congr 1
      ring

/-- With one exterior factor no distinct second slot exists. -/
theorem book_actual_signed_top_clock_hessian_one_zero (B : Option J → A₂) (x : Y) :
    bookActualSignedTopClockHessian (n:=1) B x = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [book_actual_signed_top_clock_hessian_apply]
  have h0 : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  simp only [Fin.sum_univ_one,h0,Finset.sum_empty,Finset.sum_const_zero,zero_apply]

variable [DecidableEq J]

omit [Fintype J] in
private theorem book_top_weight_derivative_coordinate (a : J) (o : Option J) :
    bookActualTopClockWeightDerivative o (Pi.single a (1:ℝ)) =
      if o = some a then -1 else 0 := by
  cases o with
  | none => simp [bookActualTopClockWeightDerivative]
  | some j =>
    by_cases hj : j=a
    · subst j
      simp [bookActualTopClockWeightDerivative]
    · simp [bookActualTopClockWeightDerivative,hj]

private theorem book_two_slot_coordinate_selector (B : Option J → A₂) (a b : J) :
    (∑ f : Fin 2 → Option J, (bookActualTopClockWeightDerivative (f 1) (Pi.single a (1:ℝ)) *
      bookActualTopClockWeightDerivative (f 0) (Pi.single b (1:ℝ))) •
        bookActualMixedNormalizedTopExterior (fun k => B (f k))) =
      bookActualMixedNormalizedTopExterior (fun k : Fin 2 => if k=0 then B (some b) else B (some a)) := by
  classical
  let p : Fin 2 → Option J := fun k => if k=0 then some b else some a
  rw [Finset.sum_eq_single p]
  · have hp : (fun k : Fin 2 => B (p k)) = fun k => if k=0 then B (some b) else B (some a) := by
      funext k
      by_cases hk : k=0 <;> simp [p,hk]
    simp [book_top_weight_derivative_coordinate,p,hp]
  · intro f _ hf
    by_cases h0 : f 0 = some b
    · have h1 : f 1 ≠ some a := by
        intro hh
        apply hf
        have h0p : f 0 = p 0 := by simpa [p] using h0
        have h1p : f 1 = p 1 := by simpa [p] using hh
        have hall : ∀ k : Fin 2, f k = p k := Fin.forall_fin_two.2 ⟨h0p,h1p⟩
        exact funext hall
      simp [book_top_weight_derivative_coordinate,h1]
    · simp [book_top_weight_derivative_coordinate,h0]
  · simp

/-- With two normalized factors, the two positive coordinate
directions give the two genuine mixed curvatures, one in either
order. The two negative clock derivatives cancel their signs. -/
theorem book_actual_signed_top_clock_hessian_two_coordinate_axes
    (B : Option J → A₂) (x : Y) (a b : J) :
    bookActualSignedTopClockHessian (n:=2) B x (Pi.single a (1:ℝ)) (Pi.single b (1:ℝ)) =
      bookActualMixedNormalizedTopExterior (fun k : Fin 2 => if k=0 then B (some b) else B (some a)) +
      bookActualMixedNormalizedTopExterior (fun k : Fin 2 => if k=0 then B (some a) else B (some b)) := by
  let T (f : Fin 2 → Option J) := bookActualMixedNormalizedTopExterior (fun k => B (f k))
  let d (f : Fin 2 → Option J) (k : Fin 2) (i : J) :=
    bookActualTopClockWeightDerivative (f k) (Pi.single i (1:ℝ))
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hR : (∑ f : Fin 2 → Option J, (d f 0 a * d f 1 b) • T f) =
      bookActualMixedNormalizedTopExterior (fun k : Fin 2 => if k=0 then B (some a) else B (some b)) := by
    calc
      _ = ∑ f : Fin 2 → Option J, (d f 1 b * d f 0 a) • T f := by
        apply Finset.sum_congr rfl
        intro f _
        rw [mul_comm]
      _ = _ := book_two_slot_coordinate_selector B b a
  calc
    _ = ∑ f : Fin 2 → Option J, ((d f 1 a * d f 0 b) • T f + (d f 0 a * d f 1 b) • T f) := by
      rw [book_actual_signed_top_clock_hessian_apply]
      simp only [Fin.sum_univ_two,he0,he1,Finset.sum_singleton,Finset.erase_singleton,
        Finset.prod_empty,one_mul,T,d]
    _ = _ := by
      rw [Finset.sum_add_distrib,hR]
      exact congrArg (fun L => L +
        bookActualMixedNormalizedTopExterior (fun k : Fin 2 => if k=0 then B (some a) else B (some b)))
          (book_two_slot_coordinate_selector B a b)

end Cannas.ActualBookNearbyFree
