import CannasHarness.Chapter30ActualFlatTorusProductHamiltonian
import CannasHarness.Chapter30ActualNativeBasicTwoFormDescent
import CannasHarness.Chapter30ActualIntegrateFiniteDegreePolynomial

/-! Every LITERAL level of the concrete flat Hamiltonian example
is present. Its true orbit quotient is the same compact T² with
exactly the same native reduced symplectic form at every clock. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle Ch30ActualBasicBand
attribute [local instance] actualFlatNativeCirclePairChartedSpace actual_flat_circle_pair_isManifold
attribute [local instance] actualFlatPrincipalThreeChartedSpace actual_flat_principal_three_isManifold
attribute [local instance] actualFlatFreeProductChartedSpace actual_flat_free_product_isManifold
local notation "EC" => StockCircleModel
local notation "E₂" => (EC×EC)
local notation "T₂" => (Circle×Circle)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "I₂" => 𝓘(ℝ,E₂)
local notation "P" => ActualFlatPrincipalThreeTorus
local notation "EP" => ActualFlatPrincipalThreeModel
local notation "IP" => 𝓘(ℝ,EP)
local notation "M" => ActualFlatFreeProduct
local notation "EM" => ActualFlatFreeProductModel
local notation "IM" => 𝓘(ℝ,EM)
local notation "π" => actualFlatTorusPrincipalProjection

def actualFlatTorusLiteralLevelInclude (t : ℝ) (p : P) : M := (p,t)

theorem actual_flat_torus_literal_level_include_smooth (t : ℝ) :
    ContMDiff IP IM ∞ (actualFlatTorusLiteralLevelInclude t) := by
  rw [modelWithCornersSelf_prod]
  have hI : ContMDiff IP IP ∞ (id:P→P) := contMDiff_id
  have hC : ContMDiff IP IR ∞ (fun _ : P=>t) := contMDiff_const
  exact hI.prodMk hC

theorem actual_flat_torus_literal_level_include_image (t : ℝ) :
    range (actualFlatTorusLiteralLevelInclude t)={p | actualFlatTorusPositiveClock p=t} := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    rfl
  · intro hp
    exact ⟨p.1,Prod.ext rfl hp.symm⟩

theorem actual_flat_torus_literal_level_include_jet (t : ℝ) (p : P) (v : EP) :
    (show EP→L[ℝ]EM from mfderiv IP IM (actualFlatTorusLiteralLevelInclude t) p) v=(v,0) := by
  have hI : HasMFDerivAt IP IP (id:P→P) p (ContinuousLinearMap.id ℝ EP) :=
    hasMFDerivAt_id p
  have hC : HasMFDerivAt IP IR (fun _ : P=>t) p (0:EP→L[ℝ]ℝ) :=
    hasMFDerivAt_const _ _
  have h : HasMFDerivAt IP IM (actualFlatTorusLiteralLevelInclude t) p
      ((ContinuousLinearMap.id ℝ EP).prod (0:EP→L[ℝ]ℝ)) := by
    rw [modelWithCornersSelf_prod]
    exact hI.prodMk hC
  exact DFunLike.congr_fun h.mfderiv v

theorem actual_flat_torus_principal_projection_jet (p : P) (v : EP) :
    (show EP→L[ℝ]E₂ from mfderiv IP I₂ π p) v=v.1 := by
  have H : (show EP→L[ℝ]E₂ from mfderiv IP I₂ π p)=ContinuousLinearMap.fst ℝ E₂ EC := by
    unfold actualFlatTorusPrincipalProjection
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  exact DFunLike.congr_fun H v

theorem actual_flat_torus_principal_projection_isOpenQuotientMap : IsOpenQuotientMap π :=
  ⟨fun p=>⟨(p,1),rfl⟩,continuous_fst,isOpenMap_fst⟩

/-- The fibers of the genuine quotient projection are exactly the
same original phase orbits, not an unrelated identification. -/
theorem actual_flat_torus_principal_fiber_iff (p q : P) :
    π p=π q ↔ ∃ g : Circle,actualFlatTorusPrincipalPhases.action g p=q := by
  constructor
  · intro h
    refine ⟨q.2*p.2⁻¹,Prod.ext h ?_⟩
    change (q.2*p.2⁻¹)*p.2=q.2
    rw [mul_assoc,inv_mul_cancel,mul_one]
  · rintro ⟨g,rfl⟩
    rfl

theorem actual_flat_torus_literal_all_levels_same_reduced_form (t : ℝ) :
    Form.pullback (E:=EP) (actualFlatTorusLiteralLevelInclude t) actualFlatTorusProductSymplectic.form =
      Form.pullback π actualFlatCirclePairSymplectic.form := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have he : v=(![v 0,v 1]:Fin 2→EP) := by funext i; fin_cases i <;> rfl
  rw [he]
  change Form.eval₂ (Form.pullback (actualFlatTorusLiteralLevelInclude t) actualFlatTorusProductTwoForm) p
      (v 0) (v 1) =
    Form.eval₂ (Form.pullback π actualFlatCirclePairForm) p (v 0) (v 1)
  rw [book_native_eval_two_form_pullback,book_native_eval_two_form_pullback,
    actual_flat_torus_literal_level_include_jet,actual_flat_torus_literal_level_include_jet,
    actual_flat_torus_principal_projection_jet,actual_flat_torus_principal_projection_jet,
    actual_flat_torus_product_two_eval]
  change Form.eval₂ actualFlatCirclePairForm p.1 (v 0).1 (v 1).1+_*0-_*0=_
  simp [actualFlatTorusPrincipalProjection]

/-- No other reduced two-form on the same true quotient is possible. -/
theorem actual_flat_torus_literal_reduced_form_unique (t : ℝ) (B : Form E₂ T₂ 2)
    (h : Form.pullback π B =
      Form.pullback (E:=EP) (actualFlatTorusLiteralLevelInclude t) actualFlatTorusProductSymplectic.form) :
    B=actualFlatCirclePairSymplectic.form :=
  actual_native_stock_basic_pullback_injective actualFlatTorusPrincipalAtlas 2
    (h.trans (actual_flat_torus_literal_all_levels_same_reduced_form t))

/-- This really is real dimension four, with reduced dimension two.
The counterexample is not an empty level or a zero-dimensional one. -/
theorem actual_flat_torus_original_and_reduced_dimensions :
    Module.finrank ℝ EM=4 ∧ Module.finrank ℝ E₂=2 := by
  norm_num [ActualFlatFreeProductModel,ActualFlatPrincipalThreeModel,
    StockCircleModel,Module.finrank_prod]

/-- On this actual counterexample every intrinsic scalar evaluation
of the reduced symplectic form is constant. In particular the
normalized volume cannot have positive exact degree. No measure
normalization or numerical value must be assumed for this obstruction. -/
theorem actual_flat_torus_original_no_exact_degree_one
    (V : SymplecticForm E₂ T₂→ℝ) {ε : ℝ} (hε : 0<ε)
    (W : ℝ→SymplecticForm E₂ T₂)
    (hW : ∀ t : ℝ,Form.pullback π (W t).form =
      Form.pullback (E:=EP) (actualFlatTorusLiteralLevelInclude t) actualFlatTorusProductSymplectic.form) :
    ¬∃ p : Polynomial ℝ,p.natDegree=1 ∧ ∀ t : ℝ,|t|<ε → p.eval t=V (W t) := by
  rintro ⟨p,hp,hvol⟩
  have he (t : ℝ) : W t=actualFlatCirclePairSymplectic := by
    have h := actual_flat_torus_literal_reduced_form_unique t (W t).form (hW t)
    have he' (a b : SymplecticForm E₂ T₂) (e : a.form=b.form) : a=b := by
      cases a
      cases b
      congr
    exact he' _ _ h
  have hP := Ch30NativeVolume.actual_degree_limited_polynomial_eq_const_of_small_clock (m:=1)
    p hp.le hε (V actualFlatCirclePairSymplectic) fun t ht=>
      (hvol t ht).trans (congrArg V (he t))
  rw [hP,Polynomial.natDegree_C] at hp
  norm_num at hp

/-- The literal reduced family is provided by the actual geometry. -/
theorem actual_flat_torus_literal_family_no_exact_degree_one
    (V : SymplecticForm E₂ T₂→ℝ) {ε : ℝ} (hε : 0<ε) :
    ¬∃ p : Polynomial ℝ,p.natDegree=1 ∧ ∀ t : ℝ,|t|<ε →
      p.eval t=V actualFlatCirclePairSymplectic :=
  actual_flat_torus_original_no_exact_degree_one V hε
    (fun _=>actualFlatCirclePairSymplectic)
    (fun t=>(actual_flat_torus_literal_all_levels_same_reduced_form t).symm)

#print axioms actual_flat_torus_literal_level_include_image
#print axioms actual_flat_torus_principal_projection_isOpenQuotientMap
#print axioms actual_flat_torus_principal_fiber_iff
#print axioms actual_flat_torus_literal_all_levels_same_reduced_form
#print axioms actual_flat_torus_literal_reduced_form_unique
#print axioms actual_flat_torus_original_and_reduced_dimensions
#print axioms actual_flat_torus_original_no_exact_degree_one
#print axioms actual_flat_torus_literal_family_no_exact_degree_one
end CannasHarness.Smooth.Ch30NativeChern
