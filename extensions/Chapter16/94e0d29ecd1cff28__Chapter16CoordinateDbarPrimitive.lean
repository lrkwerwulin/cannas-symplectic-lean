import CannasHarness.Chapter16CoordinateDbarCalculus

/-! A genuine one-coordinate Cauchy primitive on an actual finite
complex product, preserving already-zero untouched bar-partials. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16CoordinateDbarPrimitive
open Ch16CauchyKernel Ch16MixedDbarDerivatives Ch16DolbeaultElimination
open Ch16CauchyParameterDerivatives Ch16UniformLocalDbarSolver Ch16CoordinateDbarCalculus
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem update_mem_product (U : ι → Set ℂ) (i : ι) (p : CoordSpace ι)
    (hp : p ∈ Set.pi univ U) (z : ℂ) (hz : z ∈ U i) :
    Function.update p i z ∈ Set.pi univ U := by
  rw [Set.mem_univ_pi] at hp ⊢
  intro j
  by_cases h : j=i
  · subst j; simpa using hz
  · simpa [Function.update_of_ne h] using hp j

/-- Actual diagonal primitive and an actual smaller product region,
without a supplied coordinate-integration or extension operator. -/
theorem exists_coordinate_primitive (U : ι → Set ℂ) (hU : ∀ j, IsOpen (U j))
    (c : CoordSpace ι) (hc : ∀ j, c j ∈ U j)
    (f : CoordSpace ι → ℂ) (hf : ContDiffOn ℝ ∞ f (Set.pi univ U)) (i : ι) :
    ∃ V : ι → Set ℂ, (∀ j, IsOpen (V j) ∧ c j ∈ V j ∧ V j ⊆ U j) ∧
      ∃ u : CoordSpace ι → ℂ, ContDiffOn ℝ ∞ u (Set.pi univ V) ∧
        (∀ p ∈ Set.pi univ V, dbarAlong u (coordinate i) p = f p) ∧
        (∀ j, j ≠ i → (∀ p ∈ Set.pi univ U, dbarAlong f (coordinate j) p = 0) →
          ∀ p ∈ Set.pi univ V, dbarAlong u (coordinate j) p = 0) := by
  let S := Set.pi univ U
  have hS : IsOpen S := isOpen_set_pi Set.finite_univ (fun j _ => hU j)
  have hMaps (p : CoordSpace ι) (hp : p ∈ S) (z : ℂ) (hz : z ∈ U i) :
      Function.update p i z ∈ S := update_mem_product U i p hp z hz
  have hData : ContDiffOn ℝ ∞ (Function.uncurry (updatedData f i)) (S ×ˢ U i) := by
    have hh : ContDiffOn ℝ ∞ (fun q => f (updateLinear i q)) (S ×ˢ U i) :=
      hf.comp ((updateLinear i).restrictScalars ℝ).contDiff.contDiffOn
        (fun q hq => by simpa only [updateLinear_apply_all] using hMaps q.1 hq.1 q.2 hq.2)
    have he : (fun q => f (updateLinear i q)) = Function.uncurry (updatedData f i) := by
      funext q
      change f (updateLinear i q) = f (Function.update q.1 i q.2)
      rw [updateLinear_apply_all]
    rw [he] at hh
    exact hh
  obtain ⟨r,hr,hrU,u,hu,hSolve,hPreserve⟩ :=
    exists_uniform_local_solver (updatedData f i) hS (hU i) hData (c i) (hc i)
  let V (j : ι) := if j=i then ball (c i) r else U j
  have hV (j : ι) : IsOpen (V j) ∧ c j ∈ V j ∧ V j ⊆ U j := by
    by_cases h : j=i
    · subst j
      simpa [V] using (show IsOpen (ball (c i) r) ∧ c i ∈ ball (c i) r ∧ ball (c i) r ⊆ U i from
        ⟨isOpen_ball,mem_ball_self hr,hrU⟩)
    · simpa [V,h] using And.intro (hU j) (And.intro (hc j) (Subset.rfl : U j ⊆ U j))
  have hVS : Set.pi univ V ⊆ S := by
    intro p hp
    rw [Set.mem_univ_pi] at hp ⊢
    exact fun j => (hV j).2.2 (hp j)
  have hZeroI (p : CoordSpace ι) (hp : p ∈ S) (z : ℂ) (hz : z ∈ U i) :
      parameterDbar (updatedData f i) (coordinate i) p z = 0 := by
    rw [updatedData_parameter_dbar f i i p z (smoothOn_diffAt f hS hf _ (hMaps p hp z hz))]
    simp only [ite_true]
  have hUI := hPreserve (coordinate i) hZeroI
  let primitive (p : CoordSpace ι) := u p (p i)
  have hPrimitive : ContDiffOn ℝ ∞ primitive (Set.pi univ V) := by
    have hh := hu.comp ((diagonalLinear i).restrictScalars ℝ).contDiff.contDiffOn
      (fun p hp => ⟨hVS hp,mem_univ (p i)⟩)
    exact hh
  refine ⟨V,hV,primitive,hPrimitive,?_,?_⟩
  · intro p hp
    have hpS := hVS hp
    have hd := smoothOn_diffAt (Function.uncurry u) (hS.prod isOpen_univ) hu (p,p i)
      ⟨hpS,mem_univ (p i)⟩
    rw [diagonal_parameter_dbar u i i p hd,if_pos rfl,hUI p hpS,zero_add]
    have hpi : p i ∈ ball (c i) r := by simpa [V] using (Set.mem_univ_pi.mp hp) i
    rw [hSolve p hpS (p i) hpi]
    unfold updatedData
    rw [Function.update_eq_self]
  · intro j hji hZero p hp
    have hDataZero (q : CoordSpace ι) (hq : q ∈ S) (z : ℂ) (hz : z ∈ U i) :
        parameterDbar (updatedData f i) (coordinate j) q z = 0 := by
      rw [updatedData_parameter_dbar f i j q z
        (smoothOn_diffAt f hS hf _ (hMaps q hq z hz)),if_neg hji]
      exact hZero _ (hMaps q hq z hz)
    have hUJ := hPreserve (coordinate j) hDataZero
    have hd := smoothOn_diffAt (Function.uncurry u) (hS.prod isOpen_univ) hu (p,p i)
      ⟨hVS hp,mem_univ (p i)⟩
    rw [diagonal_parameter_dbar u i j p hd,if_neg hji,add_zero]
    exact hUJ p (hVS hp) (p i)

#print axioms update_mem_product
#print axioms exists_coordinate_primitive
end CannasHarness.Smooth.Ch16CoordinateDbarPrimitive
