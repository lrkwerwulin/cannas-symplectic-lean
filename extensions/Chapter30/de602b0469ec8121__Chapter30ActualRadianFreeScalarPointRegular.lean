import CannasHarness.Chapter30ActualRadianMarkedScalarMomentJet
import CannasHarness.Chapter30ActualRadianClockInfinitesimalFreeness

/-! Actual pointwise native regularity of every nonzero scalar component. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

variable {ι M E : Type*} [Fintype ι]
local notation "Y" => (ι → ℝ)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [MulAction (BookRadianTorus ι) M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IY" => 𝓘(ℝ,ι→ℝ)
local notation "IAct" => (ModelWithCorners.prod IY IE)

/-- The original left-action Hamiltonian identity i_XΩ=dμ_a and
true infinitesimal freeness imply NONZERO scalar derivative and
surjectivity onto R. Only the pairing and Hamiltonian equation at this
actual point and this direction are used. No scalar IFT is assumed. -/
theorem book_actual_radian_free_point_scalar_moment_regular
    (hAct : ContMDiff IAct IE ∞ (bookRadianRealClockAction (ι:=ι) (M:=M)))
    (μ : M → Y) (hμ : ContMDiff IE IY ∞ μ)
    (x : M) (hFree : ∀ g : BookRadianTorus ι, g • x = x → g = 1)
    (a : Y) (ha : a≠0) (Ωx : E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ v : E,
      Ωx (bookRadianMarkedAmbientOrbitJet (ι:=ι) (E:=E) x a) v =
        bookRadianMarkedScalarMomentJet (E:=E) μ a x v)
    (hΩ : ∀ u : E, (∀ v : E, Ωx u v = 0) → u = 0) :
    HasMFDerivAt IE IR (bookRadianMarkedScalarMoment μ a) x
        (bookRadianMarkedScalarMomentJet (E:=E) μ a x) ∧
      bookRadianMarkedScalarMomentJet (E:=E) μ a x ≠ 0 ∧
      Surjective (bookRadianMarkedScalarMomentJet (E:=E) μ a x) := by
  let d : E →L[ℝ] ℝ := bookRadianMarkedScalarMomentJet (E:=E) μ a x
  let J : Y →L[ℝ] E := bookRadianMarkedAmbientOrbitJet (ι:=ι) (E:=E) x
  have hi : Injective J := book_actual_radian_free_point_orbit_jet_injective (ι:=ι) (E:=E) hAct x hFree
  have hd : d ≠ 0 := by
    intro hd₀
    have hZ (v : E) : Ωx (J a) v = 0 := (hHam v).trans
      (DFunLike.congr_fun hd₀ v)
    have hJ : J a = 0 := hΩ _ hZ
    exact ha (hi (hJ.trans (map_zero J).symm))
  obtain ⟨v,hv⟩ : ∃ v : E, d v ≠ 0 := by
    by_contra hn
    apply hd
    apply ContinuousLinearMap.ext
    intro w
    by_contra hw
    exact hn ⟨w,hw⟩
  have hJ := book_radian_marked_scalar_moment_has_native_jet (E:=E) μ hμ a x
  refine ⟨hJ.congr_mfderiv hJ.mfderiv.symm,hd,fun b => ⟨(b/(d v)) • v,?_⟩⟩
  change d ((b/(d v)) • v) = b
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
end Cannas.ActualBookNearbyFree
