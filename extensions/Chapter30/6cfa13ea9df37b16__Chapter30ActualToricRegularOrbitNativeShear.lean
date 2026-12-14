import CannasHarness.Chapter30ActualNativePhaseLevelJetRadical
import CannasHarness.Chapter30ActualRegularBookFiniteOrbitGerm
import CannasHarness.Chapter29StandardCircleProductManifold

/-! At an actual original regular point the actual phase orbit
jet is the whole constraint kernel in the toric dimension.
The original stabilizer's native derivative is identity on this
kernel and on its quotient: its difference from identity squares to zero. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Topology Manifold Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ToricRegularFreeness
open Ch30ActualPhaseTangentReduction Ch30ActualFreePhaseReduction Ch30FiniteStabilizerChart
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I M : Type} [Fintype I] {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "DD" => CircleProductModel I
local notation "GG" => (I→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "ER" => RealCoordinates (2*n)
local notation "ID" => 𝓘(ℝ,DD)
local notation "IE" => 𝓘(ℝ,ER)
local notation "IM" => 𝓘(ℝ,TD)
local instance stockRegularShearAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(CircleProductModel I→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ) (p : M)

include hμ in
/-- The dimension comparison is made with the genuine original
native orbit derivative and the literal original moment derivative. -/
theorem actual_toric_regular_orbit_jet_range_eq_moment_kernel
    (hn : Fintype.card I=n) (hR : Surjective (mfderiv IE IM μ p : ER→L[ℝ]TD)) :
    (actualNativePhaseOrbitJet ψ p).toLinearMap.range=
      (actualNativePhaseMomentJet (E:=ER) μ p).toLinearMap.ker := by
  let L := actualNativePhaseOrbitJet ψ p
  let J := actualNativePhaseMomentJet (E:=ER) μ p
  have hi : Injective L := by
    letI := actualBookRegularAction ψ
    exact actual_book_regular_moment_has_injective_original_orbit_jet ψ w μ hμ p hR
  have hInc : L.toLinearMap.range≤J.toLinearMap.ker := by
    rintro v ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (actual_native_phase_orbit_jet_in_level_kernel ψ w μ hμ p x)
  have hD : finrank ℝ DD=n := by
    change finrank ℝ (I→EuclideanSpace ℝ (Fin 1))=n
    rw [Module.finrank_pi_fintype,finrank_euclideanSpace_fin]
    simpa using hn
  have hTD : finrank ℝ TD=n := by
    let e : Module.Dual ℝ DD≃ₗ[ℝ]TD := LinearMap.toContinuousLinearMap
    exact e.finrank_eq.symm.trans (Subspace.dual_finrank_eq.trans hD)
  have hr : finrank ℝ L.toLinearMap.range=n :=
    (LinearEquiv.ofInjective L.toLinearMap hi).finrank_eq.symm.trans hD
  have hSur : J.toLinearMap.range=⊤ := LinearMap.range_eq_top.mpr hR
  have hk := J.toLinearMap.finrank_range_add_finrank_ker
  have hE : finrank ℝ ER=2*n := finrank_euclideanSpace_fin
  rw [hSur,finrank_top,hTD,hE] at hk
  have hK : finrank ℝ J.toLinearMap.ker=n := by omega
  apply Submodule.eq_of_le_of_finrank_le hInc
  rw [hr,hK]

omit [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] in
/-- An original stabilizer element fixes the genuine
native orbit tangent by commutativity of the original action. -/
theorem actual_original_toric_stabilizer_fixes_native_orbit_jet
    (g : GG) (hg : ψ.action g p=p) :
    (mfderiv IE IE (ψ.action g) p : ER→L[ℝ]ER).comp (actualNativePhaseOrbitJet ψ p) =
      actualNativePhaseOrbitJet ψ p := by
  let f : GG→M := fun a=>ψ.action a p
  let s : M→M := ψ.action g
  have hf : ContMDiff ID IE ∞ f := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hs : ContMDiff IE IE ∞ s := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hEq : s ∘ f=f := by
    funext a
    change ψ.action g (ψ.action a p)=ψ.action a p
    rw [←ψ.mul,mul_comm g a,ψ.mul,hg]
  have hd := mfderiv_comp (1:GG) (hs.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  have hf1 : f 1=p := ψ.one p
  rw [hEq,hf1] at hd
  exact hd.symm

include hμ in
/-- The original moment derivative intertwines the actual
stabilizer derivative, because the original moment is invariant. -/
theorem actual_original_toric_stabilizer_fixes_native_moment_quotient
    (g : GG) (hg : ψ.action g p=p) :
    (actualNativePhaseMomentJet (E:=ER) μ p).comp
      (mfderiv IE IE (ψ.action g) p : ER→L[ℝ]ER) =
      actualNativePhaseMomentJet (E:=ER) μ p := by
  let s : M→M := ψ.action g
  have hs : ContMDiff IE IE ∞ s := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hEq : μ ∘ s=μ := funext fun y=>actual_original_phase_moment_action_invariant ψ w μ hμ g y
  have hd := mfderiv_comp p (hμ.smooth.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  change s p=p at hg
  rw [hEq,hg] at hd
  exact hd.symm

include hμ in
/-- The actual derivative is a square-zero shear; no supplied
orbit splitting, representation, or transverse coordinates. -/
theorem actual_toric_regular_original_stabilizer_native_shear
    (hn : Fintype.card I=n) (hR : Surjective (mfderiv IE IM μ p : ER→L[ℝ]TD))
    (g : GG) (hg : ψ.action g p=p) :
    let A : ER→L[ℝ]ER := mfderiv IE IE (ψ.action g) p
    ∀ v : ER,A (A v-v)=A v-v := by
  let A : ER→L[ℝ]ER := mfderiv IE IE (ψ.action g) p
  let J := actualNativePhaseMomentJet (E:=ER) μ p
  let L := actualNativePhaseOrbitJet ψ p
  have hEq := actual_toric_regular_orbit_jet_range_eq_moment_kernel μ hμ p hn hR
  have hJ : J.comp A=J := actual_original_toric_stabilizer_fixes_native_moment_quotient μ hμ p g hg
  have hL : A.comp L=L := actual_original_toric_stabilizer_fixes_native_orbit_jet p g hg
  change ∀ v : ER,A (A v-v)=A v-v
  intro v
  have hz : J (A v-v)=0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hJ v)
  have hv : A v-v∈L.toLinearMap.range := by
    rw [hEq]
    exact LinearMap.mem_ker.mpr hz
  obtain ⟨x,hx⟩ := hv
  change L x=A v-v at hx
  rw [←hx]
  exact DFunLike.congr_fun hL x

#print axioms actual_toric_regular_orbit_jet_range_eq_moment_kernel
#print axioms actual_original_toric_stabilizer_fixes_native_orbit_jet
#print axioms actual_original_toric_stabilizer_fixes_native_moment_quotient
#print axioms actual_toric_regular_original_stabilizer_native_shear
end CannasHarness.Smooth.Ch30ToricRegularFreeness
