import CannasHarness.Chapter28NativeScalarHeightLevelOverlap
import CannasHarness.Chapter28ActualBookProperOrderOrbitInScalarSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2750000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderOrbitScalarOverlap
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentOrbitCurve
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
open CannasHarness.Chapter28ActualBookProperOrderOrbitInScalarSlice
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarHeightLevelSliceJet
open CannasHarness.Chapter28NativeScalarHeightLevelOverlap
open CannasHarness.Chapter28ActualBookProperOrderScalarSliceCharacteristic

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [T2Space M] [CompactSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "V" => ActualBookUnitMoment n
local notation "IT" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- The pulled-back pointwise pairings themselves agree under the
actual native differential between these same-level scalar charts. -/
theorem actualBookProperOrderScalarLevelOverlap_pairing
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (p : S z m)
    (q₁ q₂ : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let K₁ := NativeScalarHeightKernel (E:=F) H q₁
    let K₂ := NativeScalarHeightKernel (E:=F) H q₂
    ∀ (he : H q₁ = H q₂)
      (A₁ : NativeScalarHeightLocalChart (E:=F) H q₁) (B₁ : NativeScalarHeightLevelSlice A₁)
      (A₂ : NativeScalarHeightLocalChart (E:=F) H q₂) (B₂ : NativeScalarHeightLevelSlice A₂),
      let τ := nativeScalarHeightLevelTransition A₁ B₁ A₂ B₂ he
      ∀ v ∈ τ.source, ∀ u w : K₁,
        let L : K₁ →L[ℝ] K₂ := mfderiv 𝓘(ℝ,K₁) 𝓘(ℝ,K₂) τ v
        actualBookProperOrderScalarSlicePairing z m hm hAct μ p q₂ Ω A₂ B₂ (τ v) (L u) (L w) =
          actualBookProperOrderScalarSlicePairing z m hm hAct μ p q₁ Ω A₁ B₁ v u w := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let H := actualBookProperOrderComponentHeight z m μ p
  let F := K z m p
  let K₁ := NativeScalarHeightKernel (E:=F) H q₁
  let K₂ := NativeScalarHeightKernel (E:=F) H q₂
  dsimp only
  intro he A₁ B₁ A₂ B₂ v hv u w
  let τ := nativeScalarHeightLevelTransition A₁ B₁ A₂ B₂ he
  let L : K₁ →L[ℝ] K₂ := mfderiv 𝓘(ℝ,K₁) 𝓘(ℝ,K₂) τ v
  let J₁ := nativeScalarHeightLevelSliceJet A₁ B₁ v
  let J₂ := nativeScalarHeightLevelSliceJet A₂ B₂ (τ v)
  have hJ : J₂.comp L = J₁ := (nativeScalarHeightLevelTransition_jet A₁ B₁ A₂ B₂ he v hv).2
  have hp : (B₂.chart.symm (τ v) : connectedComponent p) = (B₁.chart.symm v : connectedComponent p) :=
    nativeScalarHeightLevelTransition_base A₁ B₁ A₂ B₂ he v hv
  change actualBookProperOrderComponentPairing z m hm hAct Ω p (B₂.chart.symm (τ v) : connectedComponent p)
      (J₂ (L u)) (J₂ (L w)) =
    actualBookProperOrderComponentPairing z m hm hAct Ω p (B₁.chart.symm v : connectedComponent p)
      (J₁ u) (J₁ w)
  have hJu : J₂ (L u) = J₁ u := DFunLike.congr_fun hJ u
  have hJw : J₂ (L w) = J₁ w := DFunLike.congr_fun hJ w
  rw [hJu,hJw,hp]

/-- Fix an actual source point of two equal-height charts. The two
literal clocks agree physically; their two native time jets, signed
unit velocities, and actual radical lines transform by the derivative
of the true level transition on the common open real-time window. -/
theorem actualBookProperOrderScalarLevelOverlap_clock
    (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z m Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z m) (q₁ q₂ : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let N := connectedComponent p
    let H := actualBookProperOrderComponentHeight z m μ p
    let F := K z m p
    let K₁ := NativeScalarHeightKernel (E:=F) H q₁
    let K₂ := NativeScalarHeightKernel (E:=F) H q₂
    ∀ (he : H q₁ = H q₂)
      (A₁ : NativeScalarHeightLocalChart (E:=F) H q₁) (B₁ : NativeScalarHeightLevelSlice A₁)
      (A₂ : NativeScalarHeightLocalChart (E:=F) H q₂) (B₂ : NativeScalarHeightLevelSlice A₂),
      let τ := nativeScalarHeightLevelTransition A₁ B₁ A₂ B₂ he
      ∀ v ∈ τ.source,
        let w := τ v
        let Γ₁ := actualBookProperOrderComponentOrbitCurve z m hAct p (B₁.chart.symm v : N)
        let Γ₂ := actualBookProperOrderComponentOrbitCurve z m hAct p (B₂.chart.symm w : N)
        let γ₁ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt
          p q₁ (B₁.chart.symm v)
        let γ₂ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt
          p q₂ (B₂.chart.symm w)
        let g₁ := (B₁.chart : nativeScalarHeightLevel H q₁ → K₁) ∘ γ₁
        let g₂ := (B₂.chart : nativeScalarHeightLevel H q₂ → K₂) ∘ γ₂
        let U := Γ₁ ⁻¹' (A₁.chart.source ∩ A₂.chart.source)
        Γ₂ = Γ₁ ∧ IsOpen U ∧ 0 ∈ U ∧ ∀ t ∈ U,
          let L : K₁ →L[ℝ] K₂ := mfderiv 𝓘(ℝ,K₁) 𝓘(ℝ,K₂) τ (g₁ t)
          let d₁ : ℝ →L[ℝ] K₁ := mfderiv IR 𝓘(ℝ,K₁) g₁ t
          let d₂ : ℝ →L[ℝ] K₂ := mfderiv IR 𝓘(ℝ,K₂) g₂ t
          let R₁ := (actualBookProperOrderScalarSlicePairing z m hm hAct μ p q₁ Ω A₁ B₁ (g₁ t)).ker
          let R₂ := (actualBookProperOrderScalarSlicePairing z m hm hAct μ p q₂ Ω A₂ B₂ (g₂ t)).ker
          g₁ t ∈ τ.source ∧ τ (g₁ t) = g₂ t ∧ d₂ = L.comp d₁ ∧ L (d₁ 1) = d₂ 1 ∧
            R₁.map L.toLinearMap = R₂ := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let N := connectedComponent p
  let H := actualBookProperOrderComponentHeight z m μ p
  let F := K z m p
  let K₁ := NativeScalarHeightKernel (E:=F) H q₁
  let K₂ := NativeScalarHeightKernel (E:=F) H q₂
  let I₁ := 𝓘(ℝ,K₁)
  let I₂ := 𝓘(ℝ,K₂)
  dsimp only
  intro he A₁ B₁ A₂ B₂ v hv
  let τ := nativeScalarHeightLevelTransition A₁ B₁ A₂ B₂ he
  let w := τ v
  let Γ₁ := actualBookProperOrderComponentOrbitCurve z m hAct p (B₁.chart.symm v : N)
  let Γ₂ := actualBookProperOrderComponentOrbitCurve z m hAct p (B₂.chart.symm w : N)
  let γ₁ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q₁
    (B₁.chart.symm v)
  let γ₂ := actualBookProperOrderComponentOrbitInHeightLevel z m hm hAct μ hμ Ω hHam hAlt p q₂
    (B₂.chart.symm w)
  let g₁ := (B₁.chart : nativeScalarHeightLevel H q₁ → K₁) ∘ γ₁
  let g₂ := (B₂.chart : nativeScalarHeightLevel H q₂ → K₂) ∘ γ₂
  let U := Γ₁ ⁻¹' (A₁.chart.source ∩ A₂.chart.source)
  have h₀ := nativeScalarHeightLevelTransition_base A₁ B₁ A₂ B₂ he v hv
  have hΓ : Γ₂ = Γ₁ := congrArg (actualBookProperOrderComponentOrbitCurve z m hAct p) h₀
  have hV : v ∈ B₁.chart.target :=
    ((nativeScalarHeightLevelTransition_source A₁ B₁ A₂ B₂ he) ▸ hv).1
  have hW : w ∈ B₂.chart.target :=
    ((nativeScalarHeightLevelTransition_target A₁ B₁ A₂ B₂ he) ▸ τ.map_source hv).1
  obtain ⟨hU₁,hz₁,_,hg₁,hG₁⟩ := actualBookProperOrderScalarSliceClock_characteristic
    z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q₁ A₁ B₁ v hV
  obtain ⟨_,hz₂,_,_,hG₂⟩ := actualBookProperOrderScalarSliceClock_characteristic
    z m hm hAct μ hμ Ω hHam hAlt hΩ hND p q₂ A₂ B₂ w hW
  have hC : Continuous Γ₁ :=
    actualBookProperOrderComponentOrbitCurve_continuous z m hAct p (B₁.chart.symm v : N)
  have hU : IsOpen U := (A₁.chart.open_source.inter A₂.chart.open_source).preimage hC
  have hU0 : (0:ℝ) ∈ U := by
    have hz : Γ₂ 0 ∈ A₂.chart.source := hz₂
    rw [hΓ] at hz
    exact ⟨hz₁,hz⟩
  have hDom₁ (t : ℝ) (ht : t ∈ U) : t ∈ Γ₁ ⁻¹' A₁.chart.source := ht.1
  have hDom₂ (t : ℝ) (ht : t ∈ U) : t ∈ Γ₂ ⁻¹' A₂.chart.source := by
    rw [hΓ]
    exact ht.2
  have hChart (t : ℝ) (ht : t ∈ U) : g₁ t ∈ τ.source ∧ τ (g₁ t) = g₂ t := by
    have hb₁ : γ₁ t ∈ B₁.chart.source := by
      rw [B₁.source_eq]
      exact hDom₁ t ht
    have hb₂ : γ₂ t ∈ B₂.chart.source := by
      rw [B₂.source_eq]
      exact hDom₂ t ht
    exact nativeScalarHeightLevelTransition_of_common A₁ B₁ A₂ B₂ he (γ₁ t) (γ₂ t)
      hb₁ hb₂ (congrFun hΓ t).symm
  refine ⟨hΓ,hU,hU0,?_⟩
  intro t ht
  let L : K₁ →L[ℝ] K₂ := mfderiv I₁ I₂ τ (g₁ t)
  let d₁ : ℝ →L[ℝ] K₁ := mfderiv IR I₁ g₁ t
  let d₂ : ℝ →L[ℝ] K₂ := mfderiv IR I₂ g₂ t
  have hEq : g₂ =ᶠ[𝓝 t] τ ∘ g₁ := by
    filter_upwards [hU.mem_nhds ht] with s hs
    exact (hChart s hs).2.symm
  have hST := (nativeScalarHeightLevelTransition_smooth A₁ B₁ A₂ B₂ he).1
  have hτ := (hST.contMDiffAt (τ.open_source.mem_nhds (hChart t ht).1)).mdifferentiableAt (by simp)
  have hg₁At := (hg₁.contMDiffAt (hU₁.mem_nhds (hDom₁ t ht))).mdifferentiableAt (by simp)
  have hd : d₂ = L.comp d₁ := hEq.mfderiv_eq.trans (mfderiv_comp t hτ hg₁At)
  have hVel : L (d₁ 1) = d₂ 1 := (DFunLike.congr_fun hd (1:ℝ)).symm
  obtain ⟨_,_,_,_,_,hRad₁⟩ := hG₁ t (hDom₁ t ht)
  obtain ⟨_,_,_,_,_,hRad₂⟩ := hG₂ t (hDom₂ t ht)
  refine ⟨(hChart t ht).1,(hChart t ht).2,hd,hVel,?_⟩
  change (actualBookProperOrderScalarSlicePairing z m hm hAct μ p q₁ Ω A₁ B₁ (g₁ t)).ker.map L.toLinearMap =
    (actualBookProperOrderScalarSlicePairing z m hm hAct μ p q₂ Ω A₂ B₂ (g₂ t)).ker
  rw [hRad₁,hRad₂,Submodule.map_span,Set.image_singleton]
  change Submodule.span ℝ {L (d₁ 1)} = Submodule.span ℝ {d₂ 1}
  rw [hVel]

#print axioms actualBookProperOrderScalarLevelOverlap_pairing
#print axioms actualBookProperOrderScalarLevelOverlap_clock
end CannasHarness.Chapter28ActualBookProperOrderOrbitScalarOverlap
