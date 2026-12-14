import CannasHarness.Chapter18ActualCompactBandNormalizedAnglePullback

/-! Local diffeomorphisms at every true value and every real angle in
a compact band, not only above the original reference fiber. Derivative
injectivity of the original flow follows from the proved mixed pairing;
the actual period-frame derivative is block triangular and invertible. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice Ch06RiemannianCoordinates
variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n→ℝ) × (Fin n→ℝ))

private theorem period_self_product_eq_zero (x : Y) (hx : ∑ i : Fin n,x i*x i=0) : x=0 := by
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp hx i
    (Finset.mem_univ i)
  exact (mul_eq_zero.mp hi).elim id id

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)
variable {c : Fin n → ℝ}
variable (D : JointRegularAtlasData (E := E) (Fin n → ℝ) (actualJointIntegralMap H.f) c)

theorem actualBaseTimeEndpoint_mfderiv_injective_on_band (p : H.level c) (C : Opens Y)
    (hC : ∀ b∈C, CompactSpace (H.level b))
    (z : Y×Y) (hz : z∈H.actualBaseTimeDomain D p C) :
    Injective (show (Y×Y)→L[ℝ] E from mfderiv IYY IM (H.actualBaseTimeEndpoint D p) z) := by
  let F := H.actualBaseTimeEndpoint D p
  let L : (Y×Y)→L[ℝ]E := mfderiv IYY IM F z
  let W : E [⋀^Fin 2]→L[ℝ]ℝ := H.form.form (F z)
  have hMix (u : Y) (v : Y×Y) : W ![L (0,u),L v] = ∑ i : Fin n, u i*v.1 i := by
    have h := H.actualBaseTimeSymplecticPullback_mixed D p C hC z hz u v
    rw [show H.actualBaseTimeSymplecticPullback D p = Form.pullback (E := Y×Y) (F := E) F H.form.form from rfl,
      actualCompactPeriod_pullback_eval₂] at h
    exact h
  have hKer (u : Y×Y) (hu : L u=0) : u=0 := by
    have h₁ := hMix u.1 u
    rw [hu,W.map_coord_zero (1:Fin 2) rfl] at h₁
    have hu₁ := period_self_product_eq_zero u.1 h₁.symm
    have he : (0,u.2) = u := Prod.ext hu₁.symm rfl
    have h₂ := hMix u.2 (u.2,0)
    change W ![L (0,u.2),L (u.2,0)] = ∑ i : Fin n,u.2 i*u.2 i at h₂
    rw [he,hu,W.map_coord_zero (0:Fin 2) rfl] at h₂
    exact Prod.ext hu₁ (period_self_product_eq_zero u.2 h₂.symm)
  intro u v he
  exact sub_eq_zero.mp (hKer (u-v) (by rw [map_sub,he,sub_self]))

private theorem actualPeriodFrameSubstitutionDerivative_injective
    (v : Y → Fin n → Y) (z : Y×Y) (hInv : (periodFrameCLM (v z.1)).IsInvertible) :
    Injective (actualPeriodFrameSubstitutionDerivative v z) := by
  let L := actualPeriodFrameSubstitutionDerivative v z
  have hKer (x : Y×Y) (hx : L x=0) : x=0 := by
    change actualPeriodFrameSubstitutionDerivative v z x=0 at hx
    rw [actualPeriodFrameSubstitution_derivative_eval] at hx
    have h₁ : x.1=0 := congrArg Prod.fst hx
    have h₂ := congrArg Prod.snd hx
    change periodFrameCLM (v z.1) x.2 + ∑ i : Fin n,z.2 i • fderiv ℝ (fun b=>v b i) z.1 x.1 = 0 at h₂
    rw [h₁] at h₂
    simp only [map_zero,smul_zero,Finset.sum_const_zero,add_zero] at h₂
    have h₃ : x.2=0 := hInv.injective (h₂.trans (map_zero _).symm)
    exact Prod.ext h₁ h₃
  intro u w hw
  exact sub_eq_zero.mp (hKer (u-w) (by rw [map_sub,hw,sub_self]))

theorem actualPeriodAngleEndpoint_localDiffeomorph_on_band (p : H.level c)
    (C : Opens Y) (hC : ∀ b∈C, CompactSpace (H.level b))
    {U : Set Y} (hU : IsOpen U) (hUC : U⊆C) (hUS : U⊆D.actualNearbyLevelSectionDomain p)
    (hdim : Module.finrank ℝ E=2*n)
    (v : Y → Fin n → Y) (hV : ∀ i, ContDiffOn ℝ ∞ (fun b => v b i) U)
    (hInv : ∀ b∈U, (periodFrameCLM (v b)).IsInvertible) (z : Y×Y) (hz : z.1∈U) :
    IsLocalDiffeomorphAt IYY IM ∞ (H.actualPeriodAngleEndpoint D p v) z := by
  let W : Set (Y×Y) := Prod.fst ⁻¹' U
  let F := H.actualBaseTimeEndpoint D p
  let T := actualPeriodFrameSubstitution v
  let G := H.actualPeriodAngleEndpoint D p v
  let L : (Y×Y)→L[ℝ]E := mfderiv IYY IM G z
  have hZ : T z ∈ H.actualBaseTimeDomain D p C := ⟨hUS hz,hUC hz⟩
  have hWo : IsOpen W := hU.preimage continuous_fst
  have hG : ContMDiffOn IYY IM ∞ G W :=
    (H.actualPeriodAngleEndpoint_smooth_and_integral_law D p C hC hUC hUS v hV).1
  have hGD := (hG.contMDiffAt (hWo.mem_nhds hz)).mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
  have hMain := H.actualBaseTimeEndpoint_smooth_integral_law D p C hC
  have hF := (hMain.2.1.contMDiffAt (hMain.1.mem_nhds hZ)).mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
  have hVd (i : Fin n) : DifferentiableAt ℝ (fun b=>v b i) z.1 :=
    ((hV i).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hT := (actualPeriodFrameSubstitution_hasFDerivAt v z hVd).hasMFDerivAt
  have hTL := mfderiv_comp z hF hT.mdifferentiableAt
  change L = (mfderiv IYY IM F (T z)).comp (mfderiv IYY IYY T z) at hTL
  rw [hT.mfderiv] at hTL
  have hL : Injective L := by
    rw [hTL]
    exact (H.actualBaseTimeEndpoint_mfderiv_injective_on_band D p C hC (T z) hZ).comp
      (actualPeriodFrameSubstitutionDerivative_injective v z (hInv z.1 hz))
  have hDim : Module.finrank ℝ (Y×Y) = Module.finrank ℝ E := by
    simp [Module.finrank_prod,hdim,two_mul]
  have hS : Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim (f := L.toLinearMap)).mp hL
  let A := (LinearEquiv.ofBijective L.toLinearMap ⟨hL,hS⟩).toContinuousLinearEquiv
  have hIso : L.IsInvertible := ⟨A,rfl⟩
  apply real_manifold_localDiffeomorph_from_chart G hWo hG hz
  have hEq : L = fderiv ℝ (writtenInExtChartAt IYY IM z G) (extChartAt IYY z z) := by
    have hr : range (IYY : (Y×Y) → (Y×Y)) = univ := by simp
    simp only [L,mfderiv,hGD,if_pos,hr,fderivWithin_univ]
  rw [hEq] at hIso
  exact hIso

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actualBaseTimeEndpoint_mfderiv_injective_on_band
#print axioms ActualJointHamiltonianData.actualPeriodAngleEndpoint_localDiffeomorph_on_band
end CannasHarness.Smooth.Ch18JointRegular
