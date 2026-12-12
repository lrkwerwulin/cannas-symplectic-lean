import CannasHarness.Chapter11HoferNativeDiskBoundaryCutoffEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Audit
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => (ℝ×ℝ)
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem literal_round_contact_disk_signed_boundary_raw
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E)
    (u : P→M) (a : P→ℝ) {U : Set P} (hU : IsOpen U)
    (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (r : ℝ) (hr : 0<r) (hDisk : {q : P|q.1^2+q.2^2≤r^2}⊆U)
    (hCR : ∀ q : P,q.1^2+q.2^2<r^2→CylindricalCRAt α R (J (u q)) u a q)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℝ) (hB : ∀ q : P,q.1^2+q.2^2=r^2→a q=b) :
    let γ : ℝ→M := fun t=>u (r*Real.cos (2*Real.pi*t-Real.pi),r*Real.sin (2*Real.pi*t-Real.pi))
    let A : ℝ := ∫ t in (0:ℝ)..1,Form.eval₁ α (γ t) (mfderiv IR IE γ t (1:ℝ))
    (∀ c : AdmissibleHoferCutoff,
      (∫ q in {q : P|q.1^2+q.2^2<r^2},actualHoferDensity α u a c.toFun q ∂volume)=c.toFun b*A) ∧
    (∀ c : AdmissibleHoferCutoff,
      (∫⁻ q in {q : P|q.1^2+q.2^2<r^2},ENNReal.ofReal (actualHoferDensity α u a c.toFun q) ∂volume)=
        ENNReal.ofReal (c.toFun b*A)) ∧
    0≤A ∧
    actualOpenDomainHoferEnergy α u a {q : P|q.1^2+q.2^2<r^2}=ENNReal.ofReal A ∧
    actualOpenDomainHoferEnergy α u a {q : P|q.1^2+q.2^2<r^2}<(∞:ℝ≥0∞) := by
  refine ⟨fun c=>?_,fun c=>?_,?_⟩
  · exact (actual_native_disk_cutoff_real_stokes α hα u a hU hu ha r hr hDisk b hB c).2
  · exact actual_native_disk_cutoff_mass_eq_weighted_action α hα R hR J u a hU hu ha r hr hDisk hCR hJ b hB c
  · exact actual_native_disk_hofer_energy_eq_signed_boundary α hα R hR J u a hU hu ha r hr hDisk hCR hJ b hB

theorem actual_open_round_disk_one_form_stokes_raw
    (B : PlaneOneCoefficients) {U : Set P} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (r : ℝ) (hr : 0<r) (hDisk : {q : P|q.1^2+q.2^2≤r^2}⊆U) :
    let γ : ℝ→P := fun t=>(r*Real.cos (2*Real.pi*t-Real.pi),r*Real.sin (2*Real.pi*t-Real.pi))
    (∫ q in {q : P|q.1^2+q.2^2<r^2},
      Form.eval₂ (Form.exteriorDerivative B) q (1,0) (0,1) ∂volume) =
        ∫ t in (0:ℝ)..1,Form.eval₁ B (γ t) (deriv γ t) := by
  have hSt := (actual_native_local_round_disk_stokes B hU hB r hr hDisk).2
  refine hSt.trans (intervalIntegral.integral_congr (fun t _=>?_))
  change Form.eval₁ B (nativeHoferCircle r t) (nativeHoferCircleVelocity r t)=
    Form.eval₁ B (nativeHoferCircle r t) (deriv (nativeHoferCircle r) t)
  rw [(native_hofer_circle_velocity_hasDerivAt r t).deriv]

#print axioms literal_round_contact_disk_signed_boundary_raw
#print axioms actual_open_round_disk_one_form_stokes_raw
end CannasHarness.Smooth.Audit
