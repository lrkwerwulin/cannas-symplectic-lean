import CannasHarness.Chapter30ActualNativeFixedSectionSaturationDiffeomorph
import CannasHarness.Chapter30ActualCanonicalPhysicalReducedLayer

/-! Apply the full fixed-section result to the actual physical
individual moment level with the existing transported native
atlas. Its original orbit derivative is genuinely injective. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

variable {ι G E F H M : Type*} [Fintype ι] [DecidableEq ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
  (t : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "p" => (bookBandOrbitClass G : Lt → BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "Y" => (BookActualClockCoordinates ι)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local instance bookActualWholePrincipalPatchProductChart :
    ChartedSpace (F × BookActualClockCoordinates ι)
      (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens (BookActualClockCoordinates ι) r)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c)
    (BookActualClockCoordinates ι) (↥(bookActualClockOpens (BookActualClockCoordinates ι) r))

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] [ChartedSpace V G] [CompleteSpace V] [CompleteSpace H]
  [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M]
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IV IH)

omit [DecidableEq ι] [CompleteSpace V] [FiniteDimensional ℝ F] [CompactSpace G] [T2Space M] in
/-- Injectivity is obtained from the original Hamiltonian equation
and actual ambient/level orbit differential relation; no new
principal model is posited. -/
theorem book_actual_transported_native_orbit_derivative_injective
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : ι → L₀ → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (y : Lt) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    Injective (mfderiv IV IF (fun g : G => g • y) (1:G) : V →L[ℝ] F) := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  let dO : V →L[ℝ] F := mfderiv IV IF (fun g : G => g • y) (1:G)
  have hY : ContMDiffAt IV IE ∞ (fun a : G => a • y.val) (1:G) :=
    (D.smoothAction ((1:G),y.val)).comp (1:G) (contMDiffAt_id.prodMk contMDiffAt_const)
  have hBand := (bookActualBandLayerIncl t y).property
  have hX := (book_actual_transported_restricted_radical t P m Ω D.smoothMoment
    K.smoothPhysical D.smoothInverseFirst y hY (D.nondegenerate y.val hBand)
      (D.hamiltonian y.val hBand) 0).1
  intro a b hab
  apply m.symm.injective
  apply hX
  change dO (m (m.symm a)) = dO (m (m.symm b))
  change dO a = dO b at hab
  rw [m.apply_symm_apply,m.apply_symm_apply]
  exact hab

omit [DecidableEq ι] in
/-- On an actual individual physical level, each center admits
one original-section principal patch which is a native
diffeomorphism on the full original saturation of that section.
The return is the same positive phase, quotient and action as
the underlying native fixed-section construction. -/
theorem book_actual_transported_whole_native_principal_patch
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : ι → L₀ → F →L[ℝ] ℝ} {κ : ι → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (hMul : ContMDiff ((IV).prod IV) IV ∞ (fun a : G×G => a.1*a.2)) (y : Lt) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    let hFree := book_actual_transported_level_free t P D.freeReference
    ∃ S : BookActualCenteredOrbitSection (E:=F) (H:=H) G y,
      ∃ e : Diffeomorph IP IF (G × S.base) S.saturation ∞,
        (∀ a : G×S.base, (e a).val = a.1 • S.lift a.2) ∧
        (∀ z : S.saturation, e.symm z = (S.phase hFree z,S.baseReadout z)) ∧
        (∀ a : G×S.base, p (e a).val = a.2.val) ∧
        (∀ (g : G) (a : G×S.base), (e (g*a.1,a.2)).val = g • (e a).val) := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  let hFree := book_actual_transported_level_free t P D.freeReference
  let A := book_actual_transported_fixed_orbit_projection t P A₀
  have hAct : ContMDiff ((IV).prod IF) IF ∞ (fun z : G×Lt => z.1 • z.2) :=
    book_actual_transported_level_action_smooth t P D.smoothMoment.continuous
      K.smoothPhysical D.smoothInverseFirst D.smoothAction
  letI : ContinuousSMul G Lt := ⟨hAct.continuous⟩
  have hT (g : G) : ContMDiff IF IF ∞ (fun z : Lt => g • z) :=
    hAct.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨S⟩ := book_actual_fixed_orbit_centered_section G A hT y
  have hO (z : S.saturation) :
      Injective (mfderiv IV IF (fun g : G => g • z.val) (1:G) : V →L[ℝ] F) :=
    book_actual_transported_native_orbit_derivative_injective P t m Ω D K z.val
  let e := S.wholePhaseDiffeomorph hFree hAct A.smoothClass hMul hO
  refine ⟨S,e,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro a
    exact (S.whole_phase_diffeomorph_projection_action hFree hAct A.smoothClass hMul hO (1:G) a).1
  · intro g a
    exact (S.whole_phase_diffeomorph_projection_action hFree hAct A.smoothClass hMul hO g a).2

end Cannas.ActualBookNearbyFree
