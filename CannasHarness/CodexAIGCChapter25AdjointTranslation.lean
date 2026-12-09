import CannasHarness.CodexAIGCChapter25VerticalAdjoint

/-! §25.2, physical PDF165:b005(a). Exact right-translation equation
for the adjoint representation and the coordinate differentiation of
the equation defining a transported vector. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch25Curvature

section Group
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- Pushing Ad_g Y forward by genuine right translation gives the
value of the actual left-invariant field of Y at g. -/
theorem rightTranslation_adjointCLM_eq_leftInvariantField (g : G) (Y : D) :
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (fun b : G => b * g) 1) (adjointCLM (D := D) g Y) =
      leftInvariantField (G := G) Y g := by
  let C : G → G := fun b => g * b * g⁻¹
  let R : G → G := fun b => b * g
  let L : G → G := fun b => g * b
  have hC : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ C :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hR : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ R := contMDiff_mul_right
  have h₁ : C 1 = 1 := by simp [C]
  have hEq : R ∘ C = L := by funext b; simp [R,C,L,mul_assoc]
  let dR (b : G) : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) R b
  let dC : D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) C 1
  have hchain : (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (R ∘ C) 1) =
      (dR (C 1)).comp dC :=
    mfderiv_comp 1 (hR.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp))
  rw [hEq, h₁] at hchain
  exact (DFunLike.congr_fun hchain Y).symm

end Group

section Coordinates
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Coordinate Lie-derivative computation without differentiating an
inverse matrix. -/
theorem transportedVector_derivative_eq_coordinateBracket
    (h : ℝ × D → D) (x : D) (W : D → D) (a : ℝ → D) (a' : D)
    (hh : ContDiffAt ℝ ∞ h (0,x))
    (h0 : (fun z => h (0,z)) =ᶠ[𝓝 x] id)
    (hW : DifferentiableAt ℝ W x) (ha : HasDerivAt a a' 0)
    (ha0 : a 0 = W x)
    (he : (fun t : ℝ => fderiv ℝ h (t,x) (0,a t)) =ᶠ[𝓝 0] (fun t => W (h (t,x)))) :
    a' = fderiv ℝ W x (localFlowVelocity h x) - fderiv ℝ (localFlowVelocity h) x (W x) := by
  have hp : HasDerivAt (fun t : ℝ => (t,x)) ((1,0) : ℝ × D) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ x)
  have hq : HasDerivAt (fun t : ℝ => h (t,x)) (localFlowVelocity h x) 0 :=
    (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hp
  have hx : h (0,x) = x := h0.eq_of_nhds
  have hW' : HasFDerivAt W (fderiv ℝ W x) (h (0,x)) := by rw [hx]; exact hW.hasFDerivAt
  have hr := hW'.comp_hasDerivAt 0 hq
  let B : ℝ → D →L[ℝ] D :=
    fun t => (fderiv ℝ h (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ D)
  have hBs : DifferentiableAt ℝ B 0 := by
    let L := ((ContinuousLinearMap.compL ℝ D (ℝ × D) D).flip (ContinuousLinearMap.inr ℝ ℝ D))
    exact L.differentiableAt.comp 0
      (((hh.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).comp 0 hp.differentiableAt)
  have hBd : B 0 = ContinuousLinearMap.id ℝ D := by
    have hfd := ((hh.differentiableAt (by simp)).hasFDerivAt.comp x
      ((ContinuousLinearMap.inr ℝ ℝ D).hasFDerivAt)).fderiv
    exact hfd.symm.trans (h0.fderiv_eq.trans fderiv_id)
  have H := hBs.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
  have HB : HasDerivAt B (fderiv ℝ B 0 1) 0 := H
  have hBw := (ContinuousLinearMap.apply ℝ D (W x)).hasFDerivAt.comp_hasDerivAt 0 HB
  have hval : fderiv ℝ B 0 1 (W x) = fderiv ℝ (localFlowVelocity h) x (W x) :=
    hBw.unique (localFlow_spatialDerivative_hasDerivAt h x (W x) hh)
  have hl := HB.clm_apply ha
  change HasDerivAt (fun t : ℝ => fderiv ℝ h (t,x) (0,a t))
    (fderiv ℝ B 0 1 (a 0) + B 0 a') 0 at hl
  rw [hBd, ContinuousLinearMap.id_apply, ha0, hval] at hl
  have hsum := (hl.congr_of_eventuallyEq he.symm).unique hr
  exact eq_sub_of_add_eq (by simpa only [add_comm] using hsum)

#print axioms rightTranslation_adjointCLM_eq_leftInvariantField
#print axioms transportedVector_derivative_eq_coordinateBracket
end Coordinates
end CannasHarness.Smooth.Ch25Curvature
