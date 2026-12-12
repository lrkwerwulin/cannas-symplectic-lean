import CannasHarness.Chapter11HoferNativeGivenPlaneReebOrbit

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory Manifold Bundle
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
namespace ActualHoferNativePlaneHorizontalPatchOrbitRaw

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,ℝ×ℝ)
local notation "TB" => TangentBundle IE M

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] in
theorem literal_finite_energy_of_the_outer_logarithmic_pullback
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (J : M→E→E) (F : NativeWholePlaneCRMap α R J)
    (hE : actualOpenDomainHoferEnergy α F.u F.a (univ : Set (ℝ×ℝ))<(∞ : ℝ≥0∞)) :
    let c := fun z : ℝ×ℝ=>
      (Real.exp (2*Real.pi*z.1)*Real.cos (2*Real.pi*z.2-Real.pi),
        Real.exp (2*Real.pi*z.1)*Real.sin (2*Real.pi*z.2-Real.pi))
    actualOpenDomainHoferEnergy α (F.u∘c) (F.a∘c) (Ioi (0:ℝ)×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞) :=
  (actual_hofer_native_outer_log_polar_energy_le_plane α hα R J F).trans_lt hE

theorem literal_plane_patch_actual_contact_action_period
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    (hJ2 : ∀ (p : M) (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (hJPos : ∀ (p : M) (v : E),Form.eval₁ α p v=0→v≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (univ : Set (ℝ×ℝ))<(∞ : ℝ≥0∞))
    (hPatch : ∃ q : ℝ×ℝ,
      let w := reebProjection α R (F.u q) (mfderiv IP IE F.u q (1,0))
      0<Form.eval₂ (Form.exteriorDerivative α) (F.u q) w (J (F.u q) w)) :
    let u := fun z : ℝ×ℝ=>F.u
      (Real.exp (2*Real.pi*z.1)*Real.cos (2*Real.pi*z.2-Real.pi),
        Real.exp (2*Real.pi*z.1)*Real.sin (2*Real.pi*z.2-Real.pi))
    let A := fun s : ℝ=>∫ t in (0:ℝ)..1,
      Form.eval₁ α (u (s,t)) (mfderiv IP IE u (s,t) (0,1))
    ∃ (L : ℝ) (η : ℝ→M),0<L ∧ Tendsto A atTop (𝓝 L) ∧
      IsMIntegralCurve (I:=IE) η R.atPoint ∧
      (∀ t : ℝ,η (t+L)=η t) ∧ (∃ t,η t≠η 0) :=
  actual_finite_hofer_native_given_plane_horizontal_patch_reeb_orbit α hα R hR J hJC hJ2 hJPos F hE hPatch

#print axioms literal_finite_energy_of_the_outer_logarithmic_pullback
#print axioms literal_plane_patch_actual_contact_action_period
end ActualHoferNativePlaneHorizontalPatchOrbitRaw
