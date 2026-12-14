import CannasHarness.Chapter11HoferNativeBishopSameC0TangentOutward

/-! The chosen true seam point has the same ordinate as the given
left point in the fixed window; the original boundary derivative
is checked in the literal directed Euclidean radial vector. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => ℝ×ℝ
local notation "W" => P×P
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {i : P→M} {K : Set P}

theorem actual_same_Cayley_positive_height_at_left_point_gives_its_ordinate_seam_gap_raw
    (F : NativeFixedCharacteristicBishopFamily α X J r i K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ₂ : ∀ p v,Form.eval₁ α p v=0→J p (J p v)=-v)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (height : ℝ)
    (Q : OpenPartialHomeomorph W (ℝ×M)) (C : Set W) (hC : IsCompact C) (hCQ : C⊆Q.source)
    (σ : ℕ→ℕ) (g : P→W) (p : P) (hp : p.1=0) (γ : ℝ)
    (hgC : ContinuousOn g (ball p γ)) (hg : MapsTo g (ball p γ∩{x : P|x.1<0}) C)
    (hLim : TendstoUniformlyOn
      (fun n=>nativeHoferEvenOddExtension (nativeHoferBishopActualCayleyInChart F height Q.symm b ρ (σ n)))
      g atTop (ball p γ∩{x : P|x.1<0}))
    (hCore : ∀ n x,x∈ball p γ∩{x : P|x.1<0}→
      let y := (nativeHoferBishopCayleyFixedHeight F b ρ height (σ n) x,
        nativeHoferBishopCayleyProjection F b ρ (σ n) x)
      y∈Q.target ∧ Q.symm y∈C)
    (x : P) (hx : x∈ball p γ∩{x : P|x.1<0}) (hPos : 0<height-(Q (g x)).1) :
    let z : P := (0,x.2)
    z∈ball p γ ∧
    ∃ η>0,∀ᶠ n in atTop,
      let j := σ n
      let T := nativeCayleyDiskChart r (ρ j) (nativeCayleyRadialDir (b j))
      η≤fderiv ℝ (fun y=>F.height j (T y)-(F.boundaryHeight j-height)) z (1,0) ∧
      η/(ρ j)≤fderiv ℝ (F.height j) (T z) (r⁻¹ • T z) := by
  let z : P := (0,x.2)
  let R := -x.1
  obtain ⟨hz,hR,hCenter⟩ := native_hofer_actual_left_point_tangent_center_at_same_ball p x hp γ hx
  have hBase : nativeHoferTangentDiskCenter z R∈ball p γ := by
    change nativeHoferTangentDiskCenter z R=x at hCenter
    rw [hCenter]
    exact hx.1
  have hPos' : 0<height-(Q (g (nativeHoferTangentDiskCenter z R))).1 := by
    rw [hCenter]
    exact hPos
  obtain ⟨ℓ,_,_,m,_,_,hη,hEv⟩ :=
    actual_native_bishop_same_Cayley_C0_positive_tangent_center_forces_original_normal_gap
      F hr hα hX hJ₂ hJ b ρ hρ height Q C hC hCQ σ g isOpen_ball hgC hg hLim hCore z rfl R hR hBase hPos'
  exact ⟨hz,⟨2*(m/nativeHoferRoundLogWidth R ℓ)/R,hη,hEv.mono (fun _ h=>h.2)⟩⟩

#print axioms actual_same_Cayley_positive_height_at_left_point_gives_its_ordinate_seam_gap_raw
end CannasHarness.Smooth.Ch11HoferNativeBoundary
