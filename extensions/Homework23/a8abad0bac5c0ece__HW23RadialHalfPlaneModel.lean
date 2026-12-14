import CannasHarness.HW23ActualHalfspaceOverlap

/-! The literal real product half-plane as a native model with corners.
The verified relative chart changes have smooth model extensions on the
actual overlap images. No global excision atlas is asserted here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
noncomputable section
open Set Topology Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23RadialHalfPlaneModel
open CannasHarness.Smooth.HW23ActualHalfspaceOverlap
local notation "P" => ℝ × ℝ
local notation "HP" => ClosedRadialHalfPlane
local notation "IP" => 𝓘(ℝ,P)

private def literalRadialHalfPlaneEquiv : PartialEquiv HP P where
  toFun := Subtype.val
  invFun := fun x => ⟨(max x.1 0,x.2),le_max_right _ _⟩
  source := univ
  target := {x | 0 ≤ x.1}
  map_source' := fun x _ => x.property
  map_target' := fun _ _ => mem_univ _
  left_inv' := by
    intro x _
    apply Subtype.ext
    change (max x.val.1 0,x.val.2) = x.val
    rw [max_eq_left x.property]
  right_inv' := by
    intro x hx
    change (max x.1 0,x.2) = x
    rw [max_eq_left (show 0 ≤ x.1 from hx)]

/-- Native model-with-corners data on the exact closed half-plane of the
actual charts. The retraction clamps the first coordinate, and its
values off the half-plane are irrelevant to the overlap proof. -/
def radialHalfPlaneCorners : ModelWithCorners ℝ P HP := by
  let I := literalRadialHalfPlaneEquiv
  apply ModelWithCorners.ofConvexRange I rfl
  · intro u hu v hv a b ha hb _
    change 0 ≤ a*u.1+b*v.1
    exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  · exact continuous_subtype_val
  · exact ((continuous_fst.max continuous_const).prodMk continuous_snd).subtype_mk _
  · have hOp : IsOpen {x : P | 0 < x.1} := isOpen_lt continuous_const continuous_fst
    have hS : {x : P | 0 < x.1} ⊆ I.target := by
      intro x hx
      change 0 ≤ x.1
      exact le_of_lt (show 0 < x.1 from hx)
    exact ⟨(1,0),interior_maximal hS hOp (show (0:ℝ)<1 by norm_num)⟩

theorem radialHalfPlaneCorners_range :
    range radialHalfPlaneCorners = {x : P | 0 ≤ x.1} := by
  ext x
  constructor
  · rintro ⟨w,rfl⟩
    exact w.property
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The actual maps obtained by composing with the native half-plane
model and its inverse have smooth real extensions on the exact
source and target images, including boundary points. -/
theorem restrictedHalfspaceTransition_modelSmooth {A : Set M}
    (a₀ : A) (H K : OpenPartialHomeomorph M P)
    (hH : IsHalfspaceChartFor A H) (hK : IsHalfspaceChartFor A K)
    (hHs : ContMDiffOn 𝓘(ℝ,E) IP ∞ H H.source)
    (hHi : ContMDiffOn IP 𝓘(ℝ,E) ∞ H.symm H.target)
    (hKs : ContMDiffOn 𝓘(ℝ,E) IP ∞ K K.source)
    (hKi : ContMDiffOn IP 𝓘(ℝ,E) ∞ K.symm K.target) :
    let I := radialHalfPlaneCorners
    let R := (restrictAmbientHalfspace a₀ H hH).symm.trans (restrictAmbientHalfspace a₀ K hK)
    ContDiffOn ℝ ∞ (I ∘ R ∘ I.symm) (I '' R.source) ∧
    ContDiffOn ℝ ∞ (I ∘ R.symm ∘ I.symm) (I '' R.target) := by
  let I := radialHalfPlaneCorners
  let T := ambientHalfspaceTransition H K
  let R := (restrictAmbientHalfspace a₀ H hH).symm.trans (restrictAmbientHalfspace a₀ K hK)
  obtain ⟨hs,ht,hApply,hInv,hT,hTi⟩ :=
    restrictedHalfspaceTransition_compatible a₀ H K hH hK hHs hHi hKs hKi
  have hImg : I '' R.source ⊆ T.source := by
    rintro _ ⟨w,hw,rfl⟩
    change (w : P) ∈ T.source
    rw [hs] at hw
    exact hw
  have hImg' : I '' R.target ⊆ T.target := by
    rintro _ ⟨w,hw,rfl⟩
    change (w : P) ∈ T.target
    rw [ht] at hw
    exact hw
  refine ⟨(hT.mono hImg).congr ?_,(hTi.mono hImg').congr ?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    change (R (I.symm (I w)) : P) = T (w : P)
    rw [I.left_inv w]
    exact (hApply w hw).1
  · rintro _ ⟨w,hw,rfl⟩
    change (R.symm (I.symm (I w)) : P) = T.symm (w : P)
    rw [I.left_inv w]
    exact hInv w hw

#print axioms radialHalfPlaneCorners_range
#print axioms restrictedHalfspaceTransition_modelSmooth
end CannasHarness.Smooth.HW23RadialHalfPlaneModel
