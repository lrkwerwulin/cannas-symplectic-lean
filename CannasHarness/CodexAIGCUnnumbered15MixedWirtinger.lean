import CannasHarness.CodexAIGCUnnumbered15RealBasis

/-! Mixed ordered coordinate wedges and the literal bidegree eigencondition. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate

namespace CannasHarness.Smooth.Ch15CoordinateExtDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The eigenvalue of the actual normalized wedge is the sum of the
individual covector eigenvalues, in arbitrary degree. -/
theorem slotAction_orderedWedge_eigen (J : E →L[ℝ] E) {k : ℕ}
    (L : Fin k → E →L[ℝ] ℂ) (z : Fin k → ℂ)
    (hz : ∀ j u, L j (J u) = z j * L j u) (v : Fin k → E) :
    slotAction J (orderedWedge k L) v = (∑ j, z j) * orderedWedge k L v := by
  induction k with
  | zero =>
    simp [slotAction]
  | succ k ih =>
    rw [Fin.sum_univ_succ, orderedWedge]
    exact slotAction_covectorWedge_eigen J (L 0) (orderedWedge k (L ∘ Fin.succ)) (hz 0)
      (ih (L ∘ Fin.succ) (z ∘ Fin.succ) (fun j => hz j.succ)) v

/-- `dz` has eigenvalue i under literal insertion of the coordinate J. -/
theorem dz_mulI {n : ℕ} (j : Fin n) (u : Ch15Chart n) :
    Ch15Wirtinger.dz j (Ch15Wirtinger.mulI u) = Complex.I * Ch15Wirtinger.dz j u := by
  simp [Ch15Wirtinger.mulI, smul_eq_mul]

/-- `d(zbar)` has eigenvalue -i under literal insertion of the coordinate J. -/
theorem dzbar_mulI {n : ℕ} (j : Fin n) (u : Ch15Chart n) :
    Ch15Wirtinger.dzbar j (Ch15Wirtinger.mulI u) = -Complex.I * Ch15Wirtinger.dzbar j u := by
  simp [Ch15Wirtinger.mulI, smul_eq_mul]

/-- Number of slots carrying a dz factor. -/
def positiveSlotCount {k : ℕ} (eps : Fin k → Fin 2) : ℕ :=
  (Finset.univ.filter fun i => eps i = 0).card

theorem positiveSlotCount_le {k : ℕ} (eps : Fin k → Fin 2) :
    positiveSlotCount eps ≤ k := by
  simpa [positiveSlotCount] using
    (Finset.card_filter_le (s := (Finset.univ : Finset (Fin k))) (fun i => eps i = 0))

/-- A word of actual dz/dzbar covectors is homogeneous, regardless of
ordering or repeated factors. -/
theorem mixedOrderedWedge_bidegree {n k : ℕ} (coord : Fin k → Fin n) (eps : Fin k → Fin 2) :
    PointwiseBidegree Ch15Wirtinger.mulI (positiveSlotCount eps) (k - positiveSlotCount eps)
      (orderedWedge k (fun j => if eps j = 0 then Ch15Wirtinger.dz (coord j)
        else Ch15Wirtinger.dzbar (coord j))) := by
  have hp := positiveSlotCount_le eps
  let z := fun (j : Fin k) => if eps j = 0 then Complex.I else -Complex.I
  have hz (j : Fin k) (u : Ch15Chart n) :
      (if eps j = 0 then Ch15Wirtinger.dz (coord j) else Ch15Wirtinger.dzbar (coord j))
          (Ch15Wirtinger.mulI u) =
        z j * (if eps j = 0 then Ch15Wirtinger.dz (coord j)
          else Ch15Wirtinger.dzbar (coord j)) u := by
    by_cases hj : eps j = 0
    · simpa only [z, if_pos hj] using dz_mulI (coord j) u
    · simpa only [z, if_neg hj] using dzbar_mulI (coord j) u
  have hc : (Finset.univ.filter (fun j : Fin k => ¬ eps j = 0)).card =
      k - positiveSlotCount eps := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (fun j => eps j = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    unfold positiveSlotCount
    omega
  have hsum : (∑ j, z j) = Complex.I *
      ((positiveSlotCount eps : ℂ) - ((k - positiveSlotCount eps : ℕ) : ℂ)) := by
    simp only [z, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, hc, positiveSlotCount]
    ring
  refine ⟨by omega, fun v => ?_⟩
  rw [slotAction_orderedWedge_eigen _ _ z hz, hsum]

/-- Complex scalar multiples preserve the literal pointwise bidegree. -/
theorem pointwiseBidegree_smul (J : E →L[ℝ] E) {k p q : ℕ}
    {A : E [⋀^Fin k]→L[ℝ] ℂ} (hA : PointwiseBidegree J p q A) (a : ℂ) :
    PointwiseBidegree J p q (a • A) := by
  refine ⟨hA.1, fun v => ?_⟩
  simp only [slotAction, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  change a * slotAction J A v = _
  rw [hA.2]
  ring

/-- Bounded bidegree index of an ordered dz/dzbar word. -/
def positiveSlotDegree {k : ℕ} (eps : Fin k → Fin 2) : Fin (k+1) :=
  ⟨positiveSlotCount eps, Nat.lt_succ_of_le (positiveSlotCount_le eps)⟩

/-- Group a finite array of the actual mixed wedges by holomorphic degree. -/
def groupedMixedWedge {ι : Type*} [Fintype ι] {n k : ℕ}
    (coord : ι → Fin k → Fin n) (eps : ι → Fin k → Fin 2)
    (a : ι → ℂ) (r : Fin (k+1)) : Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ :=
  ∑ s ∈ Finset.univ.filter (fun s => positiveSlotDegree (eps s) = r),
    a s • orderedWedge k (fun j => if eps s j = 0 then Ch15Wirtinger.dz (coord s j)
      else Ch15Wirtinger.dzbar (coord s j))

theorem groupedMixedWedge_bidegree {ι : Type*} [Fintype ι] {n k : ℕ}
    (coord : ι → Fin k → Fin n) (eps : ι → Fin k → Fin 2)
    (a : ι → ℂ) (r : Fin (k+1)) :
    PointwiseBidegree Ch15Wirtinger.mulI r.val (k - r.val) (groupedMixedWedge coord eps a r) := by
  have hr : r.val ≤ k := Nat.le_of_lt_succ r.isLt
  apply pointwiseBidegree_sum _ _ (by omega)
  intro s hs
  obtain ⟨_, hs⟩ := Finset.mem_filter.mp hs
  have he := congrArg Fin.val hs
  change positiveSlotCount (eps s) = r.val at he
  simpa only [← he] using
    pointwiseBidegree_smul Ch15Wirtinger.mulI (mixedOrderedWedge_bidegree (coord s) (eps s)) (a s)

theorem sum_groupedMixedWedge {ι : Type*} [Fintype ι] {n k : ℕ}
    (coord : ι → Fin k → Fin n) (eps : ι → Fin k → Fin 2) (a : ι → ℂ) :
    (∑ r : Fin (k+1), groupedMixedWedge coord eps a r) =
      ∑ s, a s • orderedWedge k (fun j => if eps s j = 0 then Ch15Wirtinger.dz (coord s j)
        else Ch15Wirtinger.dzbar (coord s j)) :=
  Finset.sum_fiberwise Finset.univ (fun s => positiveSlotDegree (eps s)) _

#print axioms groupedMixedWedge_bidegree
#print axioms sum_groupedMixedWedge
#print axioms positiveSlotCount_le
#print axioms mixedOrderedWedge_bidegree
#print axioms pointwiseBidegree_smul
#print axioms slotAction_orderedWedge_eigen
#print axioms dz_mulI
#print axioms dzbar_mulI

end CannasHarness.Smooth.Ch15CoordinateExtDeriv
/-! §15.3, printed p.87 / PDF95:b002: expansion of a form in fixed
mixed dz/dzbar wedges, as an actual identity in chart coordinates. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ContDiff Manifold
open Set Set.powersetCard Module

namespace CannasHarness.Smooth.Ch15WirtingerBasis

open Ch15CoordinateExtDeriv Ch15RealBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multilinearity in the complex-valued covectors being wedged, even
though the tangent variables of their evaluation are real. -/
def orderedWedgeMultilinear (k : ℕ) :
    MultilinearMap ℂ (fun _ : Fin k => E →L[ℝ] ℂ) (E [⋀^Fin k]→L[ℝ] ℂ) where
  toFun := orderedWedge k
  map_update_add' := by
    intro inst L j R S
    have h : inst = (instDecidableEqFin k) := Subsingleton.elim _ _
    cases h
    exact orderedWedge_map_update_add L j R S
  map_update_smul' := by
    intro inst L j c R
    have h : inst = (instDecidableEqFin k) := Subsingleton.elim _ _
    cases h
    exact orderedWedge_map_update_smul L j c R

variable {n k : ℕ}

abbrev MixedIndex (n k : ℕ) := powersetCard (Fin (2*n)) k × (Fin k → Fin 2)

/-- Color 0 is the holomorphic covector, color 1 the antiholomorphic one. -/
def mixedCovector (j : Fin n) (ε : Fin 2) : Ch15Chart n →L[ℝ] ℂ :=
  if ε = 0 then Ch15Wirtinger.dz j else Ch15Wirtinger.dzbar j

/-- Scalar of the corresponding term in the exact inverse coordinate change. -/
def inverseScalar (xy ε : Fin 2) : ℂ :=
  if xy = 0 then 1 / 2 else
    if ε = 0 then 1 / (2 * Complex.I) else -(1 / (2 * Complex.I))

private theorem chartRealCovector_eq_sum (a : Fin (2*n)) :
    chartRealCovector a =
      ∑ ε : Fin 2, inverseScalar (finProdFinEquiv.symm a).1 ε •
        mixedCovector (finProdFinEquiv.symm a).2 ε := by
  obtain ⟨⟨b, j⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin n ≃ Fin (2*n)).surjective a
  rw [chartRealCovector, Equiv.symm_apply_apply, Fin.sum_univ_two]
  have h₁ := (Ch15Wirtinger.cartesianCovectors_eq_wirtinger j).1
  have h₂ := (Ch15Wirtinger.cartesianCovectors_eq_wirtinger j).2
  fin_cases b
  · simpa [inverseScalar, mixedCovector, smul_add] using h₁
  · change Ch15Wirtinger.dy j =
      (1 / (2 * Complex.I) : ℂ) • Ch15Wirtinger.dz j +
        (-(1 / (2 * Complex.I)) : ℂ) • Ch15Wirtinger.dzbar j
    rw [h₂]
    ext v
    let c : ℂ := 1 / (2 * Complex.I)
    change c * (Ch15Wirtinger.dz j v - Ch15Wirtinger.dzbar j v) =
      c * Ch15Wirtinger.dz j v + (-c) * Ch15Wirtinger.dzbar j v
    ring

/-- Fixed mixed wedge associated with a source real wedge and a choice of
dz or dzbar at each slot. Terms that repeat a covector may vanish. -/
def mixedShape (u : MixedIndex n k) : Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ :=
  orderedWedge k (fun j =>
    mixedCovector (finProdFinEquiv.symm (ofFinEmbEquiv.symm u.1 j)).2 (u.2 j))

/-- Product of the constant inverse-coordinate scalars in a fixed term. -/
def mixedScalar (u : MixedIndex n k) : ℂ :=
  ∏ j, inverseScalar (finProdFinEquiv.symm (ofFinEmbEquiv.symm u.1 j)).1 (u.2 j)

/-- One real coordinate wedge is exactly the sum of all corresponding
mixed dz/dzbar wedges, including the inverse-coordinate scalars. -/
theorem realShape_eq_mixedSum (s : powersetCard (Fin (2*n)) k) :
    shape (chartRealBasis n) s =
      ∑ ε : Fin k → Fin 2, mixedScalar (s, ε) • mixedShape (s, ε) := by
  rw [chart_shape_eq_orderedWedge]
  change orderedWedgeMultilinear k (fun j => chartRealCovector (ofFinEmbEquiv.symm s j)) = _
  simp only [chartRealCovector_eq_sum]
  rw [MultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun ε _ =>
    (orderedWedgeMultilinear k).map_smul_univ (fun j =>
      inverseScalar (finProdFinEquiv.symm (ofFinEmbEquiv.symm s j)).1 (ε j))
      (fun j => mixedCovector (finProdFinEquiv.symm (ofFinEmbEquiv.symm s j)).2 (ε j))

/-- The expanded coefficient is evaluation on the original real basis
tuple, multiplied by a constant from the inverse coordinate change. -/
def mixedCoefficient (A : Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ) (u : MixedIndex n k) : ℂ :=
  coefficient (chartRealBasis n) A u.1 * mixedScalar u

theorem mixedExpansion (A : Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ) :
    A = ∑ u : MixedIndex n k, mixedCoefficient A u • mixedShape u := by
  conv_lhs => rw [expansion (chartRealBasis n) A]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [realShape_eq_mixedSum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun ε _ => (mul_smul _ _ _).symm

theorem contDiffOn_mixedCoefficient {t : Set (Ch15Chart n)}
    {F : Ch15Chart n → Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ} (hF : ContDiffOn ℝ ∞ F t)
    (u : MixedIndex n k) :
    ContDiffOn ℝ ∞ (fun y => mixedCoefficient (F y) u) t :=
  (contDiffOn_coefficient hF (chartRealBasis n) u.1).mul contDiffOn_const

/-- Every smooth complex-valued form has a smooth-coefficient expansion
in actual mixed coordinate wedges on the target of its actual chart. -/
theorem atlas_mixedCoordinateExpansion {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Ch15Chart n) M] [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]
    (β : ComplexForm (Ch15Chart n) M k) (hβ : ComplexForm.IsSmooth β) (x : M) :
    let t := (chartAt (Ch15Chart n) x).target
    let a := fun u y => mixedCoefficient (ComplexForm.inChart β x y) u
    (∀ u, ContDiffOn ℝ ∞ (a u) t) ∧
      EqOn (ComplexForm.inChart β x) (fun y => ∑ u, a u y • mixedShape u) t := by
  dsimp only
  exact ⟨fun u => contDiffOn_mixedCoefficient (hβ x) u,
    fun y _ => mixedExpansion (ComplexForm.inChart β x y)⟩

#print axioms orderedWedgeMultilinear
#print axioms realShape_eq_mixedSum
#print axioms mixedExpansion
#print axioms contDiffOn_mixedCoefficient
#print axioms atlas_mixedCoordinateExpansion

end CannasHarness.Smooth.Ch15WirtingerBasis

namespace CannasHarness.Smooth.Ch15WirtingerBasis

open scoped BigOperators Manifold ContDiff
open Set Set.powersetCard Ch15CoordinateExtDeriv

variable {n k : ℕ}

/-- The same mixed expansion grouped by the number of holomorphic factors. -/
def mixedComponent (A : Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ) (r : Fin (k+1)) :
    Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ :=
  groupedMixedWedge (fun (u : MixedIndex n k) j =>
    (finProdFinEquiv.symm (ofFinEmbEquiv.symm u.1 j)).2)
    Prod.snd (mixedCoefficient A) r

theorem mixedComponent_bidegree (A : Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ) (r : Fin (k+1)) :
    PointwiseBidegree Ch15Wirtinger.mulI r.val (k-r.val) (mixedComponent A r) :=
  groupedMixedWedge_bidegree _ _ _ r

theorem mixedComponent_sum (A : Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ) :
    A = ∑ r, mixedComponent A r := by
  rw [show (∑ r, mixedComponent A r) = ∑ u : MixedIndex n k,
      mixedCoefficient A u • mixedShape u from sum_groupedMixedWedge _ _ _]
  exact mixedExpansion A

/-- §15.3 p95:b002: all smooth chart-valued forms admit the actual
grouped Wirtinger expansion into smooth pieces of the asserted types.
The terms within a piece still use mixed words, not sorted J,K indices. -/
theorem atlas_mixedComponents {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Ch15Chart n) M] [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]
    (β : ComplexForm (Ch15Chart n) M k) (hβ : ComplexForm.IsSmooth β) (x : M) :
    let t := (chartAt (Ch15Chart n) x).target
    let P := fun r y => mixedComponent (ComplexForm.inChart β x y) r
    (∀ r, ContDiffOn ℝ ∞ (P r) t) ∧
    (∀ r y, PointwiseBidegree Ch15Wirtinger.mulI r.val (k-r.val) (P r y)) ∧
    EqOn (ComplexForm.inChart β x) (fun y => ∑ r, P r y) t := by
  dsimp only
  refine ⟨?_, fun r y => mixedComponent_bidegree _ r, fun y _ => mixedComponent_sum _⟩
  intro r
  unfold mixedComponent groupedMixedWedge
  apply ContDiffOn.sum
  intro u _
  exact (contDiffOn_mixedCoefficient (hβ x) u).smul contDiffOn_const

#print axioms mixedComponent_bidegree
#print axioms mixedComponent_sum
#print axioms atlas_mixedComponents

end CannasHarness.Smooth.Ch15WirtingerBasis
