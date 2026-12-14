import CannasHarness.Chapter24ActualWeightedSamePivotOverlap

/-! Cannas da Silva §24.5. The actual phase-corrected transitions
between chosen representatives have genuine corrected roots, so the
literal different routes can be compared by their exact root ratio.
The previous uncorrected triple-pivot formulas are only a supplier. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Function Topology

namespace CannasHarness.Chapter24ActualWeightedCorrectedTripleRoot

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedPivotTransitions Chapter24ActualWeightedTriplePivot
  Chapter24ActualWeightedPivotInverse Chapter24ActualWeightedChosenPivotOverlap

variable {n : ℕ} {w : Fin n → ℕ} {i j k : Fin n}
  {v : Transverse i} {u : Transverse j} {b : Transverse k}
  {r s t : ℝ} {x : Transverse i} {y : Transverse j} {z : Transverse k}

/-- The corrected target branch is the actual fixed forward root
divided by the selected target phase. Its inverse power is exactly
the original normalized vector followed by that actual rotation. -/
def actualWeightedChosenRoot
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y) (a : Transverse i) : ℂ :=
  actualWeightedPivotForwardRoot w i j x a * (((m.phase.val : ℂˣ) : ℂ)⁻¹)

theorem actualWeightedChosenRoot_representation
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y) (a : Transverse i) :
    m.map a = actualWeightedCrossPivotByRoot w i j (actualWeightedChosenRoot m a) a := by
  rw [m.forward_eq]
  funext q
  change ((m.phase.val : ℂˣ) : ℂ)^w q.val *
      ((actualWeightedPivotForwardRoot w i j x a)⁻¹ ^ w q.val * (sliceVector i a).val q.val) =
    (actualWeightedPivotForwardRoot w i j x a * (((m.phase.val : ℂˣ) : ℂ)⁻¹))⁻¹ ^ w q.val *
      (sliceVector i a).val q.val
  rw [mul_inv_rev,inv_inv,mul_pow,mul_assoc]

theorem actualWeightedChosen_targetPivot_ne_zero
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y) (a : Transverse i)
    (ha : a ∈ m.map.source) : (sliceVector i a).val j ≠ 0 := by
  apply (mem_coordinatePatch_mk_iff w j (sliceVector i a)).1
  rw [m.same_projective a ha]
  exact (mem_coordinatePatch_mk_iff w j (sliceVector j (m.map a))).2 (by simp)

theorem actualWeightedChosenRoot_power (hj : 0 < w j)
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y) (a : Transverse i)
    (ha : a ∈ m.map.source) :
    actualWeightedChosenRoot m a ^ w j = (sliceVector i a).val j := by
  have hg : ((m.phase.val : ℂˣ) : ℂ) ^ w j = 1 :=
    (mem_rootsOfUnity' (w j) m.phase.val).1 m.phase.property
  have hr : actualWeightedPivotForwardRoot w i j x a ^ w j = (sliceVector i a).val j :=
    centeredRoot_pow (w j) hj (actualWeightedChosen_targetPivot_ne_zero m x m.source_point)
      (actualWeightedChosen_targetPivot_ne_zero m a ha)
  unfold actualWeightedChosenRoot
  rw [mul_pow,inv_pow,hg,inv_one,mul_one,hr]

theorem actualWeightedChosenRoot_ne_zero
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y) (a : Transverse i) :
    actualWeightedChosenRoot m a ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero (Units.ne_zero m.phase.val))

theorem actualWeightedChosenRoot_continuousAt
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y) :
    ContinuousAt (actualWeightedChosenRoot m) x := by
  let P := fun a : Transverse i => (sliceVector i a).val j
  have hp : Continuous P :=
    (continuous_apply j).comp (continuous_subtype_val.comp (continuous_sliceVector i))
  have hF : ContinuousAt (actualWeightedPivotForwardRoot w i j x) x :=
    ContinuousAt.comp (f := P) (x := x)
      (centeredRoot_continuousAt (w j) (actualWeightedChosen_targetPivot_ne_zero m x m.source_point))
      hp.continuousAt
  exact hF.mul continuousAt_const

def actualWeightedChosenTripleDomain
    (m₁ : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    (m₂ : ActualWeightedChosenPivotOverlap w j k u b s t y z)
    (m₃ : ActualWeightedChosenPivotOverlap w i k v b r t x z) : Set (Transverse i) :=
  (m₁.map.source ∩ m₁.map ⁻¹' m₂.map.source) ∩ m₃.map.source

theorem actualWeightedChosenTripleDomain_open
    (m₁ : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    (m₂ : ActualWeightedChosenPivotOverlap w j k u b s t y z)
    (m₃ : ActualWeightedChosenPivotOverlap w i k v b r t x z) :
    IsOpen (actualWeightedChosenTripleDomain m₁ m₂ m₃) :=
  (m₁.map.isOpen_inter_preimage m₂.map.open_source).inter m₃.map.open_source

theorem actualWeightedChosenTripleDomain_center
    (m₁ : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    (m₂ : ActualWeightedChosenPivotOverlap w j k u b s t y z)
    (m₃ : ActualWeightedChosenPivotOverlap w i k v b r t x z) :
    x ∈ actualWeightedChosenTripleDomain m₁ m₂ m₃ := by
  refine ⟨⟨m₁.source_point,?_⟩,m₃.source_point⟩
  change m₁.map x ∈ m₂.map.source
  rw [m₁.target_point_eq]
  exact m₂.source_point

def actualWeightedChosenTripleRatio
    (m₁ : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    (m₂ : ActualWeightedChosenPivotOverlap w j k u b s t y z)
    (m₃ : ActualWeightedChosenPivotOverlap w i k v b r t x z)
    (a : Transverse i) : ℂ :=
  (actualWeightedChosenRoot m₁ a * actualWeightedChosenRoot m₂ (m₁.map a))⁻¹ *
    actualWeightedChosenRoot m₃ a

theorem actualWeightedChosenTripleRatio_continuousAt
    (m₁ : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    (m₂ : ActualWeightedChosenPivotOverlap w j k u b s t y z)
    (m₃ : ActualWeightedChosenPivotOverlap w i k v b r t x z) :
    ContinuousAt (actualWeightedChosenTripleRatio m₁ m₂ m₃) x := by
  have hm : ContinuousAt (m₁.map : Transverse i → Transverse j) x :=
    m₁.map.continuousOn.continuousAt (m₁.map.open_source.mem_nhds m₁.source_point)
  have h₂ : ContinuousAt (actualWeightedChosenRoot m₂) (m₁.map x) :=
    m₁.target_point_eq.symm ▸ actualWeightedChosenRoot_continuousAt m₂
  have h₁₂ : ContinuousAt
      (fun a => actualWeightedChosenRoot m₁ a * actualWeightedChosenRoot m₂ (m₁.map a)) x :=
    (actualWeightedChosenRoot_continuousAt m₁).mul (h₂.comp hm)
  exact (h₁₂.inv₀ (mul_ne_zero (actualWeightedChosenRoot_ne_zero m₁ x)
    (actualWeightedChosenRoot_ne_zero m₂ (m₁.map x)))).mul
    (actualWeightedChosenRoot_continuousAt m₃)

theorem actualWeightedChosenTripleRatio_on_common (hj : 0 < w j) (hk : 0 < w k)
    (m₁ : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    (m₂ : ActualWeightedChosenPivotOverlap w j k u b s t y z)
    (m₃ : ActualWeightedChosenPivotOverlap w i k v b r t x z)
    (a : Transverse i) (ha : a ∈ actualWeightedChosenTripleDomain m₁ m₂ m₃) :
    ∃ g : Residual w k, ((g.val : ℂˣ) : ℂ) = actualWeightedChosenTripleRatio m₁ m₂ m₃ a ∧
      residualScale w k g (m₃.map a) = m₂.map (m₁.map a) := by
  let R := actualWeightedChosenRoot m₁ a
  let S := actualWeightedChosenRoot m₂ (m₁.map a)
  let T := actualWeightedChosenRoot m₃ a
  have h₁ : m₁.map a = actualWeightedCrossPivotByRoot w i j R a :=
    actualWeightedChosenRoot_representation m₁ a
  have h₂ : m₂.map (m₁.map a) = actualWeightedCrossPivotByRoot w j k S (m₁.map a) :=
    actualWeightedChosenRoot_representation m₂ (m₁.map a)
  have h₃ : m₃.map a = actualWeightedCrossPivotByRoot w i k T a :=
    actualWeightedChosenRoot_representation m₃ a
  have hA : a ∈ actualWeightedTripleOverlap i j k :=
    ⟨actualWeightedChosen_targetPivot_ne_zero m₁ a ha.1.1,
     actualWeightedChosen_targetPivot_ne_zero m₃ a ha.2⟩
  have hS : S^w k = (sliceVector j (actualWeightedCrossPivotByRoot w i j R a)).val k :=
    (actualWeightedChosenRoot_power hk m₂ (m₁.map a) ha.1.2).trans
      (congrArg (fun a : Transverse j => (sliceVector j a).val k) h₁)
  obtain ⟨g,hg,hg'⟩ := actualWeightedTriple_compose_residual w i j k hj hk a hA
    (actualWeightedChosenRoot_power hj m₁ a ha.1.1) hS
    (actualWeightedChosenRoot_power hk m₃ a ha.2)
  exact ⟨g,hg,(congrArg (residualScale w k g) h₃).trans
    (hg'.trans ((congrArg (actualWeightedCrossPivotByRoot w j k S) h₁.symm).trans h₂.symm))⟩

#print axioms actualWeightedChosenRoot_representation
#print axioms actualWeightedChosenRoot_power
#print axioms actualWeightedChosenRoot_continuousAt
#print axioms actualWeightedChosenTripleDomain_open
#print axioms actualWeightedChosenTripleRatio_continuousAt
#print axioms actualWeightedChosenTripleRatio_on_common

end CannasHarness.Chapter24ActualWeightedCorrectedTripleRoot
