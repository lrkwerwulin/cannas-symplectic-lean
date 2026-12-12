import CannasHarness.Chapter06RiemannianSmoothLocalIFT
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The actual transverse derivative of the flow-out is a linear
isomorphism at every original base point. This uses the literal
Euclidean time derivative and the actual source manifold derivative,
not a chosen normal-coordinate model or a supplied local collar. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 430000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch11ViterboActualTransverseCollarJet
open Ch06RiemannianCoordinates
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem actual_viterbo_transverse_linear_extension_is_equivalence
    (D : F→L[ℝ]E) (Y : E) (hD : Injective D) (hY : Y∉range D)
    (hd : Module.finrank ℝ E=1+Module.finrank ℝ F) :
    ∃ L : (ℝ×F) ≃L[ℝ] E,∀ a v,L (a,v)=a•Y+D v := by
  let A : ℝ→L[ℝ]E := (ContinuousLinearMap.id ℝ ℝ).smulRight Y
  let T : (ℝ×F)→L[ℝ]E := A.coprod D
  have hKer (z : ℝ×F) (hz : T z=0) : z=0 := by
    have hz' : z.1•Y+D z.2=0 := hz
    have hA : z.1=0 := by
      by_contra h
      apply hY
      refine ⟨(-z.1⁻¹)•z.2,?_⟩
      have he : D z.2=-(z.1•Y) := eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm] using hz')
      rw [map_smul,he,smul_neg,smul_smul,neg_mul,inv_mul_cancel₀ h,neg_smul,one_smul,neg_neg]
    have hZ : z.2=0 := by
      apply hD
      rw [map_zero]
      simpa only [hA,zero_smul,zero_add] using hz'
    exact Prod.ext hA hZ
  have hi : Injective T := by
    intro a b he
    exact sub_eq_zero.mp (hKer (a-b) (by rw [map_sub,he,sub_self]))
  have hdim : Module.finrank ℝ (ℝ×F)=Module.finrank ℝ E := by
    rw [Module.finrank_prod,Module.finrank_self,hd]
  let L := (T.toLinearMap.linearEquivOfInjective hi hdim).toContinuousLinearEquiv
  exact ⟨L,fun _ _=>rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IM" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IM
local notation "IQ" => 𝓘(ℝ,ℝ×F)
local instance (priority:=10) transverseProductChart : ChartedSpace (ℝ×F) (ℝ×M) :=
  prodChartedSpace ℝ ℝ F M
local instance transverseProductManifold : IsManifold IQ ∞ (ℝ×M) := by
  have h : IsManifold IP ∞ (ℝ×M) := IsManifold.prod (I:=IR) (I':=IM) ℝ M
  rw [modelWithCornersSelf_prod]
  exact h

theorem actual_viterbo_local_transverse_flow_chart_at_zero
    (Φ : ℝ×M→E) (hΦ : ContMDiff IP IE ∞ Φ)
    (i : M→E) (h0 : ∀p,Φ ((0:ℝ),p)=i p) (Y : M→E)
    (hT : ∀p,HasDerivAt (fun s : ℝ=>Φ (s,p)) (Y p) 0)
    (hDF : ∀p,Injective (mfderiv IM IE i p))
    (hTr : ∀p,Y p∉range (mfderiv IM IE i p))
    (hd : Module.finrank ℝ E=1+Module.finrank ℝ F) (p : M) :
    IsLocalDiffeomorphAt IP IE ∞ Φ ((0:ℝ),p) := by
  let T : F→L[ℝ]E := mfderiv IM IE i p
  obtain ⟨L,hL⟩ := actual_viterbo_transverse_linear_extension_is_equivalence T (Y p) (hDF p) (hTr p) hd
  have hM : (mfderiv IP IE Φ ((0:ℝ),p) : (ℝ×F)→L[ℝ]E)=L.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro z
    rw [mfderiv_prod_eq_add_apply (hΦ.mdifferentiableAt (by simp))]
    change mfderiv IR IE (fun s : ℝ=>Φ (s,p)) 0 z.1+
      mfderiv IM IE (fun q : M=>Φ (0,q)) p z.2=L (z.1,z.2)
    rw [mfderiv_eq_fderiv,(hT p).hasFDerivAt.fderiv,
      show (fun q : M=>Φ (0,q))=i from funext h0,hL]
    rfl
  have hm : IQ=IP := modelWithCornersSelf_prod
  have hΦ' : ContMDiff IQ IE ∞ Φ := by rw [hm]; exact hΦ
  have hD := hΦ'.mdifferentiableAt (x:=((0:ℝ),p)) (by simp)
  have hEq : (mfderiv IQ IE Φ ((0:ℝ),p) : (ℝ×F)→L[ℝ]E)=
      fderiv ℝ ((extChartAt IE (Φ ((0:ℝ),p)))∘Φ∘(extChartAt IQ ((0:ℝ),p)).symm)
        (extChartAt IQ ((0:ℝ),p) ((0:ℝ),p)) := by
    rw [mfderiv,if_pos hD]
    simp only [modelWithCornersSelf_coe,range_id,fderivWithin_univ,writtenInExtChartAt]
  have hInv : (fderiv ℝ ((extChartAt IE (Φ ((0:ℝ),p)))∘Φ∘(extChartAt IQ ((0:ℝ),p)).symm)
      (extChartAt IQ ((0:ℝ),p) ((0:ℝ),p))).IsInvertible := by
    rw [←hEq]
    refine ⟨L,?_⟩
    rw [hm]
    exact hM.symm
  rw [←hm]
  exact real_manifold_localDiffeomorph_from_chart Φ isOpen_univ hΦ'.contMDiffOn (mem_univ _) hInv

#print axioms actual_viterbo_transverse_linear_extension_is_equivalence
#print axioms actual_viterbo_local_transverse_flow_chart_at_zero
end CannasHarness.Smooth.Ch11ViterboActualTransverseCollarJet
