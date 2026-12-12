import CannasHarness.Chapter03ActualGlobalDegreeOneDeRham
import CannasHarness.Chapter18OriginalSimplyConnectedPrimitive

/-! Cannas §3.2 p25:b006: every class of the genuine global native
degree-one de Rham quotient is zero under the standard path-homotopy
criterion. This is the quotient conclusion, not a restatement of the
existence of the scalar primitive. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology Manifold ContDiff
namespace CannasHarness.Smooth.Ch03DeRhamOne
open Ch18PathPrimitive

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Transfer the actual path criterion through the univ homeomorphism
without a new topological class or a smooth contraction. -/
theorem native_same_endpoint_path_homotopy_univ
    (h : ∀ {x y : M} (γ δ : Path x y), Path.Homotopic γ δ)
    {x y : (univ : Set M)} (γ δ : Path x y) : Path.Homotopic γ δ := by
  let e := Homeomorph.Set.univ M
  let f : ContinuousMap M (univ : Set M) := ⟨e.symm,e.symm.continuous⟩
  have hG := (h (γ.map e.continuous) (δ.map e.continuous)).map f
  let hx : x = f (e x) := (e.symm_apply_apply x).symm
  let hy : y = f (e y) := (e.symm_apply_apply y).symm
  have he (g : Path x y) : ((g.map e.continuous).map f.continuous).cast hx hy = g := by
    apply Path.ext
    funext t
    exact e.symm_apply_apply (g t)
  have h' := hG.pathCast hx hy
  rwa [he γ,he δ] at h'

theorem actual_closed_native_form_exterior_primitive_on_simply_connected_manifold
    [PathConnectedSpace M] (h : ∀ {x y : M} (γ δ : Path x y), Path.Homotopic γ δ)
    (α : Form E M 1) (hS : α.IsSmooth) (hC : α.IsClosed) :
    ∃ β : Form E M 0, β.IsSmooth ∧ α = Form.exteriorDerivative β := by
  let e := Homeomorph.Set.univ M
  letI : PathConnectedSpace (univ : Set M) := e.symm.surjective.pathConnectedSpace e.symm.continuous
  let p : (univ : Set M) := Classical.choice (inferInstance : Nonempty (univ : Set M))
  obtain ⟨H,hH,_,hD⟩ := actual_simply_connected_open_closed_one_form_primitive α hS hC
    isOpen_univ (native_same_endpoint_path_homotopy_univ h) p
  have hH' : ContMDiff IE IR ∞ H := contMDiffOn_univ.mp hH
  refine ⟨nativeScalarPotentialZeroForm H,native_scalar_potential_zero_form_isSmooth H hH',?_⟩
  funext x
  apply ContinuousAlternatingMap.ext
  intro w
  rw [native_scalar_potential_zero_form_exteriorDerivative_apply H hH' x w, hD x (mem_univ x) (w 0)]
  have hW : (![w 0] : Fin 1 → E) = w := by
    funext i
    fin_cases i
    rfl
  rw [hW]

/-- The two actual submodules used for the original global degree-one quotient
coincide on a simply connected manifold. -/
theorem actual_global_deRham_one_cocycles_eq_boundaries
    [PathConnectedSpace M] (h : ∀ {x y : M} (γ δ : Path x y), Path.Homotopic γ δ) :
    actualGlobalOneCocycles E M = actualGlobalOneBoundaries E M := by
  refine le_antisymm ?_ actual_global_one_boundaries_le_cocycles
  apply Submodule.span_le.mpr
  rintro α ⟨hSU,hD⟩
  have hS := (native_form_isSmoothOn_univ_iff α).mp hSU
  have hC := (actual_native_closed_iff_pointwise_exterior_zero α hS).mpr (fun p => hD p (mem_univ p))
  obtain ⟨β,hβ,he⟩ := actual_closed_native_form_exterior_primitive_on_simply_connected_manifold h α hS hC
  exact Submodule.subset_span ⟨β,(native_form_isSmoothOn_univ_iff β).mpr hβ,fun p _ => congrFun he p⟩

/-- The genuine quotient itself is trivial; all classes, not only witness
forms presented as scalar derivatives, coincide. -/
theorem actual_global_deRham_one_subsingleton
    [PathConnectedSpace M] (h : ∀ {x y : M} (γ δ : Path x y), Path.Homotopic γ δ) :
    Subsingleton (ActualGlobalDeRhamOne E M) := by
  exact actual_native_cohomology_subsingleton_of_le _ _
    (le_of_eq (actual_global_deRham_one_cocycles_eq_boundaries (E:=E) h))

theorem actual_global_deRham_one_every_class_zero
    [PathConnectedSpace M] (h : ∀ {x y : M} (γ δ : Path x y), Path.Homotopic γ δ)
    (α : ActualGlobalDeRhamOne E M) : α = 0 :=
  @Subsingleton.elim _ (actual_global_deRham_one_subsingleton h) α 0

#print axioms native_same_endpoint_path_homotopy_univ
#print axioms actual_closed_native_form_exterior_primitive_on_simply_connected_manifold
#print axioms actual_global_deRham_one_cocycles_eq_boundaries
#print axioms actual_global_deRham_one_subsingleton
#print axioms actual_global_deRham_one_every_class_zero

end CannasHarness.Smooth.Ch03DeRhamOne
