import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Topology Bundle Function
open scoped ContDiff Manifold ENat
namespace CannasHarness.Smooth.Ch27RegularBandLift
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Original derivative evaluated on a true native tangent vector.
Target identification is the actual real model tangent. -/
def scalarNativeDifferential (f : M → ℝ) (q : M) : TangentSpace IE q →L[ℝ] ℝ :=
  mfderiv IE IR f q

/-- Construct a genuine native local smooth section through a given
tangent vector, using the actual tangent bundle trivialization. -/
theorem exists_actual_local_tangent_section (p : M) (v : TangentSpace IE p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ V : (x : M) → TangentSpace IE x,
        V p = v ∧ ContMDiffOn IE (IE).tangent ∞
          (fun x => (⟨x,V x⟩ : TangentBundle IE M)) U := by
  let e := trivializationAt E (TangentSpace IE) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let a := (e (⟨p,v⟩ : TangentBundle IE M)).2
  let V : (x : M) → TangentSpace IE x := fun x => e.symm x a
  have hV : V p = v := e.symm_apply_apply_mk hp v
  have hprod : ContMDiffOn IE ((IE).prod IE) ∞ (fun x : M => (x,a)) e.baseSet :=
    contMDiffOn_id.prodMk contMDiffOn_const
  have hc := (e.contMDiffOn_symm (n := ∞)).comp hprod
    (fun x hx => e.mem_target.mpr hx)
  exact ⟨e.baseSet,e.open_baseSet,hp,V,hV,hc.congr (fun x hx => e.mk_symm hx a)⟩

/-- Actual original derivative applied to a genuine native smooth
section is a smooth real scalar. This is the real tangent map followed
by the actual standard real tangent-bundle coordinate, not assumed
smoothness of a raw pointwise derivative in a fixed model. -/
theorem scalarNativeDifferential_eval_contMDiffOn (f : M → ℝ)
    (hf : ContMDiff IE IR ∞ f) (U : Set M) (V : (x : M) → TangentSpace IE x)
    (hV : ContMDiffOn IE (IE).tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle IE M)) U) :
    ContMDiffOn IE IR ∞ (fun x => scalarNativeDifferential (E := E) f x (V x)) U := by
  have ht : ContMDiff (IE).tangent (IR).tangent ∞ (tangentMap IE IR f) :=
    hf.contMDiff_tangentMap (by simp)
  have hs : ContMDiff (IR).tangent IR ∞ (fun p : TangentBundle IR ℝ => p.2) :=
    contMDiff_snd_tangentBundle_modelSpace ℝ IR
  exact hs.comp_contMDiffOn (ht.comp_contMDiffOn hV)

/-- From actual df≠0, construct a true tangent probe with a smooth
differential evaluation, nonzero at the original point. -/
theorem exists_actual_nonzero_differential_probe (f : M → ℝ)
    (hf : ContMDiff IE IR ∞ f) (p : M) (hp : scalarNativeDifferential (E := E) f p ≠ 0) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ V : (x : M) → TangentSpace IE x,
        ContMDiffOn IE (IE).tangent ∞ (fun x => (⟨x,V x⟩ : TangentBundle IE M)) U ∧
        ContMDiffOn IE IR ∞ (fun x => scalarNativeDifferential (E := E) f x (V x)) U ∧
        scalarNativeDifferential (E := E) f p (V p) ≠ 0 := by
  have hv : ∃ v : TangentSpace IE p, scalarNativeDifferential (E := E) f p v ≠ 0 := by
    by_contra! h
    apply hp
    apply ContinuousLinearMap.ext
    intro v
    exact h v
  obtain ⟨v,hv⟩ := hv
  obtain ⟨U,hU,hpU,V,hvp,hV⟩ := exists_actual_local_tangent_section p v
  exact ⟨U,hU,hpU,V,hV,scalarNativeDifferential_eval_contMDiffOn f hf U V hV,
    by rwa [hvp]⟩

/-- The ORIGINAL regular-point locus is open, proved by the actual
nonzero native derivative probe and true smooth evaluation. -/
theorem actual_scalar_regular_points_open (f : M → ℝ) (hf : ContMDiff IE IR ∞ f) :
    IsOpen {x : M | scalarNativeDifferential (E := E) f x ≠ 0} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨U,hU,hpU,V,_hV,hη,hpη⟩ := exists_actual_nonzero_differential_probe f hf p hp
  let A := U ∩ (fun x => scalarNativeDifferential (E := E) f x (V x)) ⁻¹' ({0} : Set ℝ)ᶜ
  have hA : IsOpen A := hη.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have hpa : p ∈ A := ⟨hpU,hpη⟩
  refine Filter.mem_of_superset (hA.mem_nhds hpa) ?_
  intro x hx hzero
  exact hx.2 (by simp only [mem_singleton_iff,hzero,zero_apply])

#print axioms scalarNativeDifferential
#print axioms exists_actual_local_tangent_section
#print axioms scalarNativeDifferential_eval_contMDiffOn
#print axioms exists_actual_nonzero_differential_probe
#print axioms actual_scalar_regular_points_open
end CannasHarness.Smooth.Ch27RegularBandLift
