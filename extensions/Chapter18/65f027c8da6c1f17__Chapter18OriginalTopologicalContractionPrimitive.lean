import CannasHarness.Chapter18LocalPotentialEndpointHomotopy
import CannasHarness.Chapter18ClosedOneFormLocalPotentialAtlas
import CannasHarness.Chapter18ActualLocalClosedContractionFlowEquivalence

/-! Cannas p114:b009: on a truly contractible original open manifold domain
a smooth closed one-form has an actual smooth scalar primitive. The
contraction is purely continuous; no smooth replacement is used. -/

set_option autoImplicit false

open Filter Set
open scoped Topology ContDiff Manifold

namespace CannasHarness.Smooth.Ch18PathPrimitive

open CannasHarness.Smooth.Ch18ActualFlowPreservation
open CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [FiniteDimensional ℝ E]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Extend by zero only as a convention for the Lean function type. No
smoothness across the boundary of the original open domain is asserted. -/
noncomputable def actualExtendOpenPotential {U : Set M} (K : U → ℝ) (x : M) : ℝ :=
  open Classical in
  if h : x ∈ U then K ⟨x,h⟩ else 0

omit [TopologicalSpace M] in
@[simp] theorem actual_extend_open_potential_apply {U : Set M} (K : U → ℝ) (x : U) :
    actualExtendOpenPotential K x = K x := dif_pos x.prop

/-- A coherent family of actual local primitive values gives an open-domain
smooth function with the original full native differential. -/
theorem actual_native_differential_of_local_potential_values
    (a : Form E M 1) (haS : a.IsSmooth) (haC : a.IsClosed)
    {U : Set M} (hU : IsOpen U) (K : U → ℝ)
    (hK : (actualClosedOneFormLocalPotentialAtlas a haS haC hU).CarriesOn id univ K) :
    ContMDiffOn IE IR ∞ (actualExtendOpenPotential K) U ∧
      ∀ x ∈ U, ∀ v : TangentSpace IE x, mfderiv IE IR (actualExtendOpenPotential K) x v = a x ![v] := by
  have hLocal (x : M) (hx : x ∈ U) :
      ContMDiffAt IE IR ∞ (actualExtendOpenPotential K) x ∧
        ∀ v : TangentSpace IE x, mfderiv IE IR (actualExtendOpenPotential K) x v = a x ![v] := by
    let z : U := ⟨x,hx⟩
    obtain ⟨i,hi,he⟩ := hK z (mem_univ z)
    let P := actualNativePotentialPatch a haS haC hU i
    let C := K z - P.potential x
    have he' : ∀ᶠ y : U in 𝓝 z,
        actualExtendOpenPotential K (y : M) = P.potential y + C := by
      rw [nhdsWithin_univ] at he
      filter_upwards [he] with y hy
      change K y - P.potential y = K z - P.potential x at hy
      rw [actual_extend_open_potential_apply]
      dsimp only [C]
      linarith
    have he'' := (eventually_nhds_subtype_iff U z
      (fun y => actualExtendOpenPotential K y = P.potential y + C)).mp he'
    rw [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hx)] at he''
    have hE : actualExtendOpenPotential K =ᶠ[𝓝 x] (P.potential + fun _ => C) := he''
    have hi' : x ∈ P.domain := hi
    have hp := P.smooth.contMDiffAt (P.open_domain.mem_nhds hi')
    have hSOn : ContMDiffOn IE IR ∞ (P.potential + fun _ => C) P.domain :=
      actual_native_real_linear_pair_smoothOn
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
        P.smooth contMDiffOn_const
    have hS := hSOn.contMDiffAt (P.open_domain.mem_nhds hi')
    refine ⟨hS.congr_of_eventuallyEq hE,fun v => ?_⟩
    rw [hE.mfderiv_eq (I:=IE) (I':=IR)]
    let dP : E →L[ℝ] ℝ := mfderiv IE IR P.potential x
    let dC : E →L[ℝ] ℝ := mfderiv IE IR (fun _ : M => C) x
    have hAdd : (mfderiv IE IR (P.potential + fun _ => C) x : E →L[ℝ] ℝ) = dP + dC :=
      mfderiv_add (hp.mdifferentiableAt (by simp))
        (mdifferentiableAt_const (I:=IE) (I':=IR))
    have hZero : dC = 0 := mfderiv_const
    have hR : dP + dC = dP := (congrArg (fun D : E →L[ℝ] ℝ => dP + D) hZero).trans (add_zero dP)
    exact (DFunLike.congr_fun (hAdd.trans hR) v).trans (P.differential x hi' v)
  exact ⟨fun x hx => (hLocal x hx).1.contMDiffWithinAt,fun x hx => (hLocal x hx).2⟩

/-- A true topological contraction of the actual open subtype. It need not be
smooth, and the path of the contraction point need not be fixed in between. -/
structure ActualTopologicalContractionOn {U : Set M} (p : U) (F : unitInterval × U → U) : Prop where
  continuous : Continuous F
  constant_at_zero : ∀ x, F (0,x) = p
  identity_at_one : ∀ x, F (1,x) = x

/-- The actual primitive obtained by local-potential continuation along the
continuous contraction, centered at the original topological contraction point. -/
theorem actual_topologically_contracted_open_closed_one_form_primitive
    (a : Form E M 1) (haS : a.IsSmooth) (haC : a.IsClosed)
    {U : Set M} (hU : IsOpen U) {p : U} {F : unitInterval × U → U}
    (hF : ActualTopologicalContractionOn p F) :
    ∃ H : M → ℝ, ContMDiffOn IE IR ∞ H U ∧ H p = 0 ∧
      ∀ x ∈ U, ∀ v : TangentSpace IE x, mfderiv IE IR H x v = a x ![v] := by
  let A := actualClosedOneFormLocalPotentialAtlas a haS haC hU
  let K (x : U) : ℝ :=
    actualContinuousPathIntegral A (actualStripPath F hF.continuous p hF.constant_at_zero x)
  let G : U → ℝ := fun x => K x - K p
  have hG : A.CarriesOn id univ G := by
    intro x _
    obtain ⟨i,hi,he⟩ := actual_path_integral_is_potential_at_strip_endpoint
      A F hF.continuous p hF.constant_at_zero x
    have hi' : x ∈ A.domain i := hF.identity_at_one x ▸ hi
    refine ⟨i,hi',?_⟩
    rw [nhdsWithin_univ]
    filter_upwards [he] with y hy
    change K y - A.potential i (F (1,y)) = K x - A.potential i (F (1,x)) at hy
    rw [hF.identity_at_one y,hF.identity_at_one x] at hy
    change (K y - K p) - A.potential i y = (K x - K p) - A.potential i x
    linarith
  obtain ⟨hS,hD⟩ := actual_native_differential_of_local_potential_values a haS haC hU G hG
  exact ⟨actualExtendOpenPotential G,hS,(actual_extend_open_potential_apply G p).trans
    (sub_self (K p)),hD⟩

omit [FiniteDimensional ℝ E] in
/-- Uniqueness of a normalized primitive uses true continuous paths, not
differentiability of paths or the existence of a smooth contraction. -/
theorem actual_native_normalized_primitive_unique_of_continuous_paths
    {U : Set M} (hU : IsOpen U) (p : U)
    (hPath : ∀ q : U, Nonempty (Path p q)) (H G : M → ℝ)
    (hH : ContMDiffOn IE IR ∞ H U) (hG : ContMDiffOn IE IR ∞ G U)
    (h0 : H p = G p)
    (hD : ∀ x ∈ U, ∀ v : TangentSpace IE x, mfderiv IE IR H x v = mfderiv IE IR G x v) :
    EqOn H G U := by
  let B := H - G
  have hBS : ContMDiffOn IE IR ∞ B U := actual_native_real_linear_pair_smoothOn
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) hH hG
  have hBD (x : M) (hx : x ∈ U) (v : TangentSpace IE x) : mfderiv IE IR B x v = 0 := by
    have hp := (hH.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hq := (hG.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    change mfderiv IE IR (H - G) x v = 0
    rw [mfderiv_sub hp hq]
    change (show ℝ from mfderiv IE IR H x v) - (show ℝ from mfderiv IE IR G x v) = 0
    rw [hD x hx v,sub_self]
  intro x hx
  obtain ⟨γ⟩ := hPath ⟨x,hx⟩
  have hγ : Continuous (fun t : unitInterval => (γ t : M)) := continuous_subtype_val.comp γ.continuous
  have hLoc (t : unitInterval) : (fun s => B (γ s)) =ᶠ[𝓝 t] fun _ => B (γ t) :=
    hγ.continuousAt.eventually
      (actual_zero_native_differential_locally_constant hU hBS hBD (γ t).prop)
  have he := scalar_locally_constant_eq (fun t => B (γ t)) hLoc 1 0
  rw [γ.target,γ.source] at he
  change H x - G x = H p - G p at he
  exact sub_eq_zero.mp (he.trans (sub_eq_zero.mpr h0))

/-- The original Hamiltonian sign, on any topologically contractible open
subset of the original manifold, from genuine symplectic local flow germs. -/
theorem actual_topologically_contracted_open_hamiltonian_of_preserving_germs
    (w : SymplecticForm E M) (X : (x : M) → TangentSpace IE x)
    (hLocal : ∀ x : M, ∃ (Φ : ℝ × M → M) (T : Set ℝ) (V : Set M),
      x ∈ V ∧ ActualOriginalLocalFlowOn X Φ T V ∧ ActualOriginalLocalFlowPreserves w Φ T V)
    {U : Set M} (hU : IsOpen U) {p : U} {F : unitInterval × U → U}
    (hF : ActualTopologicalContractionOn p F) :
    ∃ H : M → ℝ, ContMDiffOn IE IR ∞ H U ∧ H p = 0 ∧
      ∀ x ∈ U, ∀ v : TangentSpace IE x,
        Form.eval₂ w.form x (X x) v = mfderiv IE IR H x v := by
  have hCover : ActualOriginalLocalFlowCover X := by
    intro x
    obtain ⟨Φ,T,V,hx,h,_⟩ := hLocal x
    exact ⟨Φ,T,V,hx,h⟩
  obtain ⟨H,hS,h0,hD⟩ := actual_topologically_contracted_open_closed_one_form_primitive _
    (actual_local_flow_cover_contraction_smooth w X hCover)
    (actual_preserving_local_flow_cover_contraction_closed w X hLocal) hU hF
  exact ⟨H,hS,h0,fun x hx v =>
    (actualOriginalLeftContraction_eval w X x v).symm.trans (hD x hx v).symm⟩

#print axioms actual_extend_open_potential_apply
#print axioms actual_native_differential_of_local_potential_values
#print axioms actual_topologically_contracted_open_closed_one_form_primitive
#print axioms actual_native_normalized_primitive_unique_of_continuous_paths
#print axioms actual_topologically_contracted_open_hamiltonian_of_preserving_germs

end CannasHarness.Smooth.Ch18PathPrimitive
