import CannasHarness.Chapter28ActualBookProperOrderOrbitScalarOverlap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentPairing
open CannasHarness.Chapter28ActualBookProperOrderComponentMomentRegularity
open CannasHarness.Chapter28ActualBookProperOrderOrbitHeight
open CannasHarness.Chapter28ActualBookProperOrderOrbitInScalarSlice
open CannasHarness.Chapter28NativeScalarHeightLocalChart
open CannasHarness.Chapter28NativeScalarHeightLiteralLevelSlice
open CannasHarness.Chapter28NativeScalarHeightLevelOverlap
open CannasHarness.Chapter28ActualBookProperOrderScalarSliceCharacteristic
open CannasHarness.Chapter28ActualBookProperOrderOrbitScalarOverlap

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

/-- The two original order-two charts may have different centers and
different original kernel models. On the actual same-height overlap,
the actual change-of-chart derivative is invertible and transports
the literal two-slot pairing. -/
theorem raw_actual_book_order_two_overlap_pairing (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (p : S z 2)
    (q₁ q₂ : connectedComponent p) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let F := K z 2 p
    let K₁ := NativeScalarHeightKernel (E:=F) H q₁
    let K₂ := NativeScalarHeightKernel (E:=F) H q₂
    ∀ (he : H q₁ = H q₂)
      (A₁ : NativeScalarHeightLocalChart (E:=F) H q₁) (B₁ : NativeScalarHeightLevelSlice A₁)
      (A₂ : NativeScalarHeightLocalChart (E:=F) H q₂) (B₂ : NativeScalarHeightLevelSlice A₂),
      let τ := nativeScalarHeightLevelTransition A₁ B₁ A₂ B₂ he
      ∀ v ∈ τ.source,
        let L : K₁ →L[ℝ] K₂ := mfderiv 𝓘(ℝ,K₁) 𝓘(ℝ,K₂) τ v
        Bijective L ∧ ∀ u w : K₁,
          actualBookProperOrderScalarSlicePairing z 2 hm hAct μ p q₁ Ω A₁ B₁ v u w =
            actualBookProperOrderScalarSlicePairing z 2 hm hAct μ p q₂ Ω A₂ B₂ (τ v) (L u) (L w) := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  dsimp only
  intro he A₁ B₁ A₂ B₂ v hv
  exact ⟨(nativeScalarHeightLevelTransition_jet A₁ B₁ A₂ B₂ he v hv).1,fun u w =>
    (actualBookProperOrderScalarLevelOverlap_pairing z 2 hm hAct μ Ω p q₁ q₂ he A₁ B₁ A₂ B₂ v hv u w).symm⟩

/-- Test the native transition on the actual positive-unit initial
clock velocities, not on two abstract span generators. -/
theorem raw_actual_book_order_two_overlap_initial_orbit_velocity (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (μ : M → V) (hμ : ContMDiff IE IV ∞ μ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (X : D) (u : E),
      Ω x (actualOriginalVertexOrbitJet («D»:=D) (E:=E) (G:=T) x X) u =
        (show E →L[ℝ] ℝ from mfderiv IE IR (fun y ↦ μ y X) x) u)
    (hAlt : ∀ (x : M) u, Ω x u u = 0)
    (hΩ : actualBookProperOrderPhasePreserves z 2 Ω)
    (hND : ∀ x : M, ∀ u, (∀ w, Ω x u w = 0) → u = 0)
    (p : S z 2) (q₁ q₂ : connectedComponent p) :
    let hm : 0 < 2 := by decide
    letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
    let H := actualBookProperOrderComponentHeight z 2 μ p
    let F := K z 2 p
    let K₁ := NativeScalarHeightKernel (E:=F) H q₁
    let K₂ := NativeScalarHeightKernel (E:=F) H q₂
    ∀ (he : H q₁ = H q₂)
      (A₁ : NativeScalarHeightLocalChart (E:=F) H q₁) (B₁ : NativeScalarHeightLevelSlice A₁)
      (A₂ : NativeScalarHeightLocalChart (E:=F) H q₂) (B₂ : NativeScalarHeightLevelSlice A₂),
      let τ := nativeScalarHeightLevelTransition A₁ B₁ A₂ B₂ he
      ∀ v ∈ τ.source,
        let g₁ := (B₁.chart : nativeScalarHeightLevel H q₁ → K₁) ∘
          actualBookProperOrderComponentOrbitInHeightLevel z 2 hm hAct μ hμ Ω hHam hAlt
            p q₁ (B₁.chart.symm v)
        let g₂ := (B₂.chart : nativeScalarHeightLevel H q₂ → K₂) ∘
          actualBookProperOrderComponentOrbitInHeightLevel z 2 hm hAct μ hμ Ω hHam hAlt
            p q₂ (B₂.chart.symm (τ v))
        let L : K₁ →L[ℝ] K₂ := mfderiv 𝓘(ℝ,K₁) 𝓘(ℝ,K₂) τ v
        let d₁ : ℝ →L[ℝ] K₁ := mfderiv IR 𝓘(ℝ,K₁) g₁ 0
        let d₂ : ℝ →L[ℝ] K₂ := mfderiv IR 𝓘(ℝ,K₂) g₂ 0
        d₂ = L.comp d₁ ∧ L (d₁ 1) = d₂ 1 ∧
          (actualBookProperOrderScalarSlicePairing z 2 hm hAct μ p q₁ Ω A₁ B₁ v).ker.map L.toLinearMap =
            (actualBookProperOrderScalarSlicePairing z 2 hm hAct μ p q₂ Ω A₂ B₂ (τ v)).ker := by
  let hm : 0 < 2 := by decide
  letI := actualBookProperOrderComponentChartedSpace z 2 hm hAct p
  dsimp only
  intro he A₁ B₁ A₂ B₂ v hv
  let τ := nativeScalarHeightLevelTransition A₁ B₁ A₂ B₂ he
  have hv₁ : v ∈ B₁.chart.target :=
    ((nativeScalarHeightLevelTransition_source A₁ B₁ A₂ B₂ he) ▸ hv).1
  have hv₂ : τ v ∈ B₂.chart.target :=
    ((nativeScalarHeightLevelTransition_target A₁ B₁ A₂ B₂ he) ▸ τ.map_source hv).1
  obtain ⟨_,_,h₁,_,_⟩ := actualBookProperOrderScalarSliceClock_characteristic
    z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q₁ A₁ B₁ v hv₁
  obtain ⟨_,_,h₂,_,_⟩ := actualBookProperOrderScalarSliceClock_characteristic
    z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q₂ A₂ B₂ (τ v) hv₂
  obtain ⟨_,_,h0,ht⟩ := actualBookProperOrderScalarLevelOverlap_clock
    z 2 hm hAct μ hμ Ω hHam hAlt hΩ hND p q₁ q₂ he A₁ B₁ A₂ B₂ v hv
  have h := (ht 0 h0).2.2
  rw [h₁,h₂] at h
  exact h

#print axioms raw_actual_book_order_two_overlap_pairing
#print axioms raw_actual_book_order_two_overlap_initial_orbit_velocity
