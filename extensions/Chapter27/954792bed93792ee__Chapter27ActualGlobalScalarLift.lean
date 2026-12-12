import CannasHarness.Chapter27ActualScalarNativeDifferentialProbe
import Mathlib.Geometry.Manifold.Algebra.LieGroup
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
noncomputable section
open Set Filter Topology Function Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27RegularBandLift
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Any actual smooth scalar right-hand side whose CLOSED support stays
away from the genuine critical set admits an actual smooth native lift.
At genuine regular points, divide an actual nonzero tangent probe by
its derivative value; away from the CLOSED support use the zero germ.
Stock convex-section PoU gluing preserves BOTH equations. Here there is
no metric, global vector field, local section or cutoff-extension input. -/
theorem exists_actual_scalar_native_lift
    (f rhs : M → ℝ) (hf : ContMDiff IE IR ∞ f) (hrhs : ContMDiff IE IR ∞ rhs)
    (hreg : tsupport rhs ⊆ {x : M | scalarNativeDifferential (E := E) f x ≠ 0}) :
    ∃ V : SmoothVectorField E M,
      (∀ x : M, scalarNativeDifferential (E := E) f x (V.atPoint x) = rhs x) ∧
      ∀ x : M, rhs x = 0 → V.atPoint x = 0 := by
  let P : (x : M) → Set (TangentSpace IE x) :=
    fun x => {v | scalarNativeDifferential (E := E) f x v = rhs x ∧ (rhs x = 0 → v = 0)}
  have hP (x : M) : Convex ℝ (P x) := by
    intro u hu v hv a b _ha _hb hab
    have hu' : scalarNativeDifferential (E := E) f x u = rhs x ∧ (rhs x = 0 → u = 0) := hu
    have hv' : scalarNativeDifferential (E := E) f x v = rhs x ∧ (rhs x = 0 → v = 0) := hv
    refine ⟨?_,?_⟩
    · rw [map_add,map_smul,map_smul,hu'.1,hv'.1,smul_eq_mul,smul_eq_mul,← add_mul,hab,one_mul]
    · intro hz
      rw [hu'.2 hz,hv'.2 hz,smul_zero,smul_zero,add_zero]
  have hLoc (p : M) : ∃ U ∈ 𝓝 p, ∃ V : (x : M) → TangentSpace IE x,
      ContMDiffOn IE (IE).tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle IE M)) U ∧
      ∀ x ∈ U, V x ∈ P x := by
    by_cases hp : scalarNativeDifferential (E := E) f p = 0
    · have hout : p ∈ (tsupport rhs)ᶜ := fun hp' => hreg hp' hp
      refine ⟨(tsupport rhs)ᶜ,isClosed_closure.isOpen_compl.mem_nhds hout,(fun _ => 0),?_,?_⟩
      · exact (contMDiff_zeroSection (IB := IE) ℝ (TangentSpace IE)).contMDiffOn
      · intro x hx
        have hz : rhs x = 0 := notMem_support.mp (fun hs => hx (subset_closure hs))
        exact ⟨(map_zero _).trans hz.symm,fun _ => rfl⟩
    · obtain ⟨U,hU,hpU,W,hW,hη,hpη⟩ := exists_actual_nonzero_differential_probe f hf p hp
      let η : M → ℝ := fun x => scalarNativeDifferential (E := E) f x (W x)
      let A := U ∩ η ⁻¹' ({0} : Set ℝ)ᶜ
      have hA : IsOpen A := hη.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
      have hpa : p ∈ A := ⟨hpU,hpη⟩
      have hnz (x : M) (hx : x ∈ A) : η x ≠ 0 := hx.2
      let V : (x : M) → TangentSpace IE x := fun x => (rhs x / η x) • W x
      have hscale : ContMDiffOn IE IR ∞ (fun x => rhs x / η x) A :=
        hrhs.contMDiffOn.div₀ (hη.mono (fun _ h => h.1)) hnz
      have hV : ContMDiffOn IE (IE).tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle IE M)) A :=
        hscale.smul_section (hW.mono (fun _ h => h.1))
      refine ⟨A,hA.mem_nhds hpa,V,hV,?_⟩
      intro x hx
      refine ⟨?_,?_⟩
      · change scalarNativeDifferential (E := E) f x ((rhs x / η x) • W x) = rhs x
        rw [map_smul,smul_eq_mul]
        change rhs x / η x * η x = rhs x
        exact div_mul_cancel₀ _ (hnz x hx)
      · intro hz
        change (rhs x / η x) • W x = 0
        rw [hz,zero_div,zero_smul]
  obtain ⟨V,hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local IE (TangentSpace IE) P hP hLoc
  let VV : SmoothVectorField E M := ⟨V,V.contMDiff⟩
  exact ⟨VV,(fun x => (hV x).1),fun x => (hV x).2⟩

#print axioms exists_actual_scalar_native_lift
end CannasHarness.Smooth.Ch27RegularBandLift
