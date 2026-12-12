import CannasHarness.Chapter28ActualOrbitReadoutKernel
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.Clopen

/-! Actual original stabilizer is all of a connected group when the
literal native orbit differential has full kernel. Prove it from the
checked local readout/section, not a supplied stabilizer Lie atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeKernelTopFixedPoint
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
variable {psi : SmoothAction D G E M} {p : M}

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem actual_readout_parameter_subsingleton_of_native_kernel_top
    (F : ActualOrbitLocalFactorization psi p)
    (hK : nativeOrbitKernel (ψ := psi) (p := p)=⊤) : Subsingleton F.parameter := by
  have hR : mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1=0 := by
    ext b
    have hb : b∈(mfderiv ID 𝓘(ℝ,F.parameter) F.readout 1).ker := by
      rw [actualReadout_kernel F,hK]
      trivial
    exact hb
  have hRead : MDifferentiableAt ID 𝓘(ℝ,F.parameter) F.readout (F.sectionMap F.center) := by
    rw [F.section_center]
    exact (actualReadout_smoothAt F).mdifferentiableAt (by simp)
  have hSec := (actualSection_smoothAt F).mdifferentiableAt (by simp)
  have hComp := mfderiv_comp F.center hRead hSec
  have hEq : F.readout ∘ F.sectionMap =ᶠ[𝓝 F.center] id := by
    filter_upwards [F.parameters_open.mem_nhds F.parameters_center] with a ha
    exact F.readout_section a ha
  have hId : mfderiv 𝓘(ℝ,F.parameter) 𝓘(ℝ,F.parameter) (F.readout ∘ F.sectionMap) F.center=
      ContinuousLinearMap.id ℝ F.parameter := by
    rw [Filter.EventuallyEq.mfderiv_eq hEq,mfderiv_id]
    rfl
  rw [F.section_center,hR,ContinuousLinearMap.zero_comp] at hComp
  have hzero : ContinuousLinearMap.id ℝ F.parameter=0 := hId.symm.trans hComp
  refine ⟨fun a b ↦ ?_⟩
  have ha : a=0 := congrArg (fun f : F.parameter→L[ℝ]F.parameter ↦ f a) hzero
  have hb : b=0 := congrArg (fun f : F.parameter→L[ℝ]F.parameter ↦ f b) hzero
  exact ha.trans hb.symm

/-- A full native orbit kernel actually produces an open stabilizer. -/
theorem actual_stabilizer_open_of_native_kernel_top
    (hK : nativeOrbitKernel (ψ := psi) (p := p)=⊤) : IsOpen (psi.stabilizer p : Set G) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  obtain ⟨F⟩ := exists_actual_original_orbit_local_factorization psi p
  letI : Subsingleton F.parameter := actual_readout_parameter_subsingleton_of_native_kernel_top F hK
  have hSub : F.domain⊆(psi.stabilizer p : Set G) := by
    intro g hg
    change psi.action g p=p
    rw [F.orbit_factor g hg,Subsingleton.elim (F.readout g) F.center,F.section_center,psi.one]
  exact (psi.stabilizer p).isOpen_of_mem_nhds
    (Filter.mem_of_superset (F.domain_open.mem_nhds F.domain_one) hSub)

/-- Connected original G has no hidden other components after the
actual open-stabilizer construction. -/
theorem actual_fixed_point_of_native_kernel_top [PreconnectedSpace G]
    (hK : nativeOrbitKernel (ψ := psi) (p := p)=⊤) : ∀g : G,psi.action g p=p := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup ID ∞
  have ho := actual_stabilizer_open_of_native_kernel_top hK
  have hcl : IsClopen (psi.stabilizer p : Set G) := ⟨(psi.stabilizer p).isClosed_of_isOpen ho,ho⟩
  have hu : (psi.stabilizer p : Set G)=univ := hcl.eq_univ ⟨1,(psi.stabilizer p).one_mem⟩
  intro g
  have hg : g∈(psi.stabilizer p : Set G) := hu.symm ▸ mem_univ g
  exact hg

end CannasHarness.Chapter28NativeKernelTopFixedPoint
