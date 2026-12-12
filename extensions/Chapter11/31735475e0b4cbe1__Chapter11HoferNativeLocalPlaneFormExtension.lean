import CannasHarness.Chapter11HoferNativeRectangularStokes
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A true coefficient extension that agrees near every point of
an actual compact set. The target manifold map itself is never
extended or assumed smooth outside its supplied neighborhood. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open Set Filter Function Metric Manifold
open scoped Topology ContDiff Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeDisk
open Ch11HoferEnergy Ch16LocalExteriorCalculus
local notation "P" => CylinderModel

theorem exists_native_plane_one_form_smooth_extension_near_compact
    (B : PlaneOneCoefficients) {K U : Set P} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K⊆U) (hB : ContDiffOn ℝ ∞ B U) :
    ∃ C : PlaneOneCoefficients,ContDiff ℝ ∞ C ∧ ∀ x∈K,C=ᶠ[𝓝 x] B := by
  obtain ⟨d,hd,hD⟩ := hK.exists_cthickening_subset_open hU hKU
  let S := Metric.thickening d K
  let T := Metric.cthickening (d/2) K
  have hTS : T⊆S := Metric.cthickening_subset_thickening' hd (half_lt_self hd) K
  obtain ⟨f,hf,_,hSup,hOne⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (𝓘(ℝ,P)) (n:=(⊤:ℕ∞)) Metric.isOpen_thickening
      Metric.isClosed_cthickening hTS
  have hf' : ContDiff ℝ ∞ f := hf.contDiff
  let G : PlaneOneCoefficients := fun z=>f z • B z
  refine ⟨G,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x∈U
    · exact hf'.contDiffAt.smul ((hB x hx).contDiffAt (hU.mem_nhds hx))
    · have hxc : x∈(Metric.cthickening d K)ᶜ := fun h=>hx (hD h)
      apply (contDiffAt_const (c:=(0 : P [⋀^Fin 1]→L[ℝ]ℝ))).congr_of_eventuallyEq
      have hE : ∀ᶠ y : P in 𝓝 x,y∉Metric.cthickening d K :=
        Metric.isClosed_cthickening.isOpen_compl.mem_nhds hxc
      refine hE.mono (fun y hy=>?_ )
      have hyS : y∉S := fun h=>hy (Metric.thickening_subset_cthickening d K h)
      have hyF : f y=0 := by
        by_contra! h
        apply hyS
        change y∈Metric.thickening d K
        rw [←hSup]
        exact h
      change f y • B y=0
      rw [hyF,zero_smul]
  · intro x hx
    have hxt : x∈Metric.thickening (d/2) K :=
      Metric.self_subset_thickening (half_pos hd) K hx
    have hE : ∀ᶠ y : P in 𝓝 x,y∈Metric.thickening (d/2) K :=
      Metric.isOpen_thickening.mem_nhds hxt
    refine hE.mono (fun y hy=>?_ )
    have hyT : y∈T := Metric.thickening_subset_cthickening (d/2) K hy
    change f y • B y=B y
    rw [(hOne y).mp hyT,one_smul]

theorem native_plane_form_exterior_eq_of_eventuallyEq
    (B C : PlaneOneCoefficients) (z : P) (h : B=ᶠ[𝓝 z] C) :
    Form.exteriorDerivative B z=Form.exteriorDerivative C z := by
  rw [exteriorDerivative_model,exteriorDerivative_model]
  unfold extDeriv
  rw [h.fderiv_eq (𝕜:=ℝ)]

#print axioms exists_native_plane_one_form_smooth_extension_near_compact
#print axioms native_plane_form_exterior_eq_of_eventuallyEq
end CannasHarness.Smooth.Ch11HoferNativeDisk
