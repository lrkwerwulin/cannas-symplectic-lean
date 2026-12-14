import CannasHarness.Chapter11HoferNativeBishopCommonAngleMeasureBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16500000
noncomputable section
open Set Function Manifold MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_literal_common_angle_contact_pushforward_and_budget_raw
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hK : IsCompact K) (hKU : K⊆U) :
    let C := ∫ q in K,|nativeHoferPlaneExteriorDensity (Form.pullback ι α) q| ∂volume
    0≤C ∧ ENNReal.ofReal C<(∞:ℝ≥0∞) ∧
    ∀ (n : ℕ) (b : P) (ρ : ℝ),0<ρ→
      let u := F.projection n
      let e := fun t : ℝ=>nativeCayleyDiskChart r ρ (nativeCayleyRadialDir b) ((0,t):P)
      let γ := fun s : ℝ=>polarCoord.symm (r,2*Real.pi*s-Real.pi)
      let η := fun c : ℝ→P=>fun t : ℝ=>Form.eval₁ α (u (c t)) (mfderiv IR IE (u∘c) t (1:ℝ))
      let ν := ((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
        (fun t=>ENNReal.ofReal (η γ t))
      let μ := Measure.map e ((volume : Measure ℝ).withDensity
        (fun t=>ENNReal.ofReal (η e t)))
      let A := ∫ t in (0:ℝ)..1,η γ t
      μ=Measure.map γ ν ∧
      ν (Icc (0:ℝ) 1)ᶜ=0 ∧
      ν univ=ENNReal.ofReal A ∧ μ univ=ENNReal.ofReal A ∧
      μ univ≤ENNReal.ofReal C ∧ ν univ≤ENNReal.ofReal C :=
  actual_native_bishop_fixed_angle_and_circle_total_common_finite_budget
    F hr hα hX hJJ hPos hU hι hK hKU

#print axioms actual_literal_common_angle_contact_pushforward_and_budget_raw

