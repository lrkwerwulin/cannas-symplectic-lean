import CannasHarness.CodexAIGCUnnumbered18SmoothContraction
import CannasHarness.CodexAIGCUnnumbered17HodgeOverlap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

/-! §26.1, PDF p.172 b007–009: the native contraction-class map and
canonical vector-field map. No claim about a bundled Lie sequence is made. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch26HamiltonianExact

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Smooth scalar Hamiltonians in the existing manifold model. -/
def SmoothHamiltonians (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  {f : M → ℝ // ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f}

/-- Actual smooth vector fields whose symplectic contractions are closed. -/
def SymplecticFields (w : SymplecticForm E M) :=
  {X : SmoothVectorField E M // IsSymplecticVectorField w X}

/-- Actual smooth fields admitting a global Hamiltonian. -/
def HamiltonianFields (w : SymplecticForm E M) :=
  {X : SmoothVectorField E M // ∃ H, IsHamiltonianVectorField w H X}

def symplecticClass (w : SymplecticForm E M) (X : SymplecticFields w) :
    DeRhamCohomology E M univ 1 :=
  contractionDeRhamClass w X.1 (smooth_actualSymplecticContraction w X.1) X.2

/-- Exactness at the middle of b008, for the actual contraction class and
the Hamiltonian predicate, before bundling Lie operations. -/
theorem symplecticClass_eq_zero_iff (w : SymplecticForm E M) (X : SymplecticFields w) :
    symplecticClass w X = 0 ↔ ∃ Y : HamiltonianFields w, Y.1 = X.1 := by
  rw [symplecticClass, contractionDeRhamClass_eq_zero_iff_hamiltonian]
  exact ⟨fun h => ⟨⟨X.1, h⟩, rfl⟩, fun ⟨Y, h⟩ => h ▸ Y.2⟩

/-- The actual exterior differential of a scalar Hamiltonian is closed. -/
theorem scalarDifferentialForm_isClosed (H : SmoothHamiltonians E M) :
    (scalarDifferentialForm (E := E) H.1).IsClosed := by
  rw [← exteriorDerivative_functionZeroForm H.1 H.2]
  intro p y hy
  let e := chartAt E p
  let a := functionZeroForm (E := E) H.1
  have ha : a.IsSmooth := (functionZeroForm_isSmooth_iff H.1).mpr H.2
  rw [extDerivWithin_congr' (Ch17HodgeOverlap.realExteriorDerivative_inChart a ha p) hy]
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top)
  apply extDerivWithin_extDerivWithin_eqOn (ha p) h2 e.open_target.uniqueDiffOn
  exact ⟨hy, subset_closure (by rwa [e.open_target.interior_eq])⟩

/-- The genuine inclusion of Hamiltonian fields into symplectic fields. -/
def HamiltonianFields.incl (w : SymplecticForm E M) (X : HamiltonianFields w) :
    SymplecticFields w :=
  ⟨X.1, by
    obtain ⟨H,h⟩ := X.2
    have hh := (hamiltonianVectorField_iff_contraction_scalarDifferential w H X.1).mp h
    unfold IsSymplecticVectorField
    rw [hh.2]
    exact scalarDifferentialForm_isClosed ⟨H,hh.1⟩⟩

theorem hamiltonianFields_incl_injective (w : SymplecticForm E M) :
    Function.Injective (HamiltonianFields.incl w) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : SymplecticFields w => z.1) h)

theorem symplecticClass_eq_zero_iff_mem_range (w : SymplecticForm E M)
    (X : SymplecticFields w) :
    symplecticClass w X = 0 ↔ X ∈ Set.range (HamiltonianFields.incl w) := by
  rw [symplecticClass_eq_zero_iff]
  exact ⟨fun ⟨Y,h⟩ => ⟨Y,Subtype.ext h⟩, fun ⟨Y,h⟩ => ⟨Y,congrArg Subtype.val h⟩⟩

/-- Surjectivity part of b008 on the actual global de Rham quotient.
This declaration states the assertion, not a proof of smooth covector inversion. -/
def symplecticClassSurjectiveStatement (w : SymplecticForm E M) : Prop :=
  Function.Surjective (symplecticClass w)

/-- Uniqueness of the underlying field in b009, with no regularity hypothesis
on the pointwise inverse beyond what the Hamiltonian witness already proves. -/
theorem hamiltonianVector_eq_of_generates (w : SymplecticForm E M) (H : M → ℝ)
    (X : SmoothVectorField E M) (h : IsHamiltonianVectorField w H X) :
    hamiltonianVector w H = X.atPoint := by
  have hf := ((hamiltonianVectorField_iff_contraction_scalarDifferential w H X).mp h).2
  funext p
  apply (contractionEquiv w p).injective
  change contractionEquiv w p ((contractionEquiv w p).symm (scalarDifferentialForm H p)) =
    (Form.contract w.form X.atPoint) p
  rw [LinearEquiv.apply_symm_apply]
  exact (congrFun hf p).symm

/-- The range of the actual pointwise Hamiltonian assignment consists exactly
of the underlying values of fields admitting a smooth scalar Hamiltonian. -/
theorem field_mem_hamiltonian_range_iff (w : SymplecticForm E M) (X : SmoothVectorField E M) :
    (∃ H : SmoothHamiltonians E M, hamiltonianVector w H.1 = X.atPoint) ↔
      ∃ H, IsHamiltonianVectorField w H X := by
  constructor
  · rintro ⟨H, h⟩
    refine ⟨H.1, (hamiltonianVectorField_iff_contraction_scalarDifferential w H.1 X).mpr ⟨H.2, ?_⟩⟩
    funext p
    change contractionEquiv w p (X.atPoint p) = scalarDifferentialForm H.1 p
    rw [← congrFun h p]
    exact (contractionEquiv w p).apply_symm_apply _
  · rintro ⟨H, h⟩
    exact ⟨⟨H,h.1⟩, hamiltonianVector_eq_of_generates w H X h⟩

/-- The pointwise kernel in b009 is precisely the scalar functions with zero
differential. The connectedness step to a global constant is separate. -/
theorem hamiltonianVector_eq_zero_iff (w : SymplecticForm E M) (H : M → ℝ) :
    (∀ p, hamiltonianVector w H p = 0) ↔
      ∀ p, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p = 0 := by
  let e := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
    (F := ℝ) (0 : Fin 1)).toLinearEquiv
  constructor
  · intro h p
    let d : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p
    have hp : (contractionEquiv w p).symm (e d) = (0 : E) := h p
    have hv := congrArg (contractionEquiv w p).toLinearMap hp
    change (contractionEquiv w p) ((contractionEquiv w p).symm (e d)) =
      (contractionEquiv w p) (0 : E) at hv
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_zero] at hv
    exact e.injective (hv.trans e.map_zero.symm)
  · intro h p
    let d : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H p
    have hd : d = 0 := h p
    change (contractionEquiv w p).symm (e d) = (0 : E)
    rw [hd, e.map_zero, LinearEquiv.map_zero]

/-- Constants lie in the center for the literal Poisson bracket in b007. -/
theorem poissonBracket_const_left (w : SymplecticForm E M) (c : ℝ) (H : M → ℝ) :
    poissonBracket w (fun _ => c) H = 0 := by
  funext p
  have h := (hamiltonianVector_eq_zero_iff w (fun _ => c)).mpr (fun _ => mfderiv_const)
  change (w.form p) ![hamiltonianVector w (fun _ => c) p, hamiltonianVector w H p] = 0
  rw [h p]
  exact (w.form p).map_coord_zero (i := 0) rfl

omit [FiniteDimensional ℝ E] in
/-- A smooth scalar function with zero differential is locally constant,
without imposing connectedness on the base. -/
theorem scalar_locallyConstant_of_zeroDifferential (H : SmoothHamiltonians E M)
    (h : ∀ p, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) H.1 p = 0) : IsLocallyConstant H.1 := by
  apply ((IsLocallyConstant.tfae H.1).out 0 4).mpr
  intro p
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source E p
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  have he : e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) :=
    mdifferentiable_chart (I := 𝓘(ℝ,E)) p
  let f : E → ℝ := H.1 ∘ e.symm
  have hmd (x : E) (hx : x ∈ Metric.ball (e p) ε) :
      MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x :=
    (H.2.mdifferentiableAt (by simp)).comp x (he.mdifferentiableAt_symm (hball hx))
  have hfd : DifferentiableOn ℝ f (Metric.ball (e p) ε) :=
    fun x hx => (mdifferentiableAt_iff_differentiableAt.mp (hmd x hx)).differentiableWithinAt
  have hz (x : E) (hx : x ∈ Metric.ball (e p) ε) : fderiv ℝ f x = 0 := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp x (H.2.mdifferentiableAt (by simp))
      (he.mdifferentiableAt_symm (hball hx)), h (e.symm x)]
    exact ContinuousLinearMap.zero_comp _
  have hc : Set.EqOn f (fun _ : E => f (e p)) (Metric.ball (e p) ε) :=
    Metric.isOpen_ball.eqOn_of_fderiv_eq (convex_ball (e p) ε).isPreconnected
      hfd (differentiableOn_const _) (fun x hx => by simpa only [fderiv_fun_const, Pi.zero_apply] using hz x hx)
      (Metric.mem_ball_self hε) rfl
  refine ⟨e.source ∩ e ⁻¹' Metric.ball (e p) ε,
    e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball,
    ⟨hp, Metric.mem_ball_self hε⟩, ?_⟩
  intro q hq
  simpa only [f, Function.comp_apply, e.left_inv hp, e.left_inv hq.1] using hc hq.2

/-- On a connected manifold, the kernel of the literal pointwise assignment
in b009 is precisely the constant functions, not merely locally constant ones. -/
theorem hamiltonianVector_eq_zero_iff_constant [ConnectedSpace M]
    (w : SymplecticForm E M) (H : SmoothHamiltonians E M) :
    (∀ p, hamiltonianVector w H.1 p = 0) ↔ ∃ c : ℝ, H.1 = fun _ => c := by
  constructor
  · intro h
    let p : M := Classical.choice inferInstance
    have hc := scalar_locallyConstant_of_zeroDifferential H
      ((hamiltonianVector_eq_zero_iff w H.1).mp h)
    exact ⟨H.1 p, funext fun q => hc.apply_eq_of_preconnectedSpace q p⟩
  · rintro ⟨c,h⟩
    rw [h, hamiltonianVector_eq_zero_iff]
    exact fun _ => mfderiv_const

#print axioms symplecticClass
#print axioms symplecticClass_eq_zero_iff
#print axioms scalarDifferentialForm_isClosed
#print axioms HamiltonianFields.incl
#print axioms hamiltonianFields_incl_injective
#print axioms symplecticClass_eq_zero_iff_mem_range
#print axioms symplecticClassSurjectiveStatement
#print axioms hamiltonianVector_eq_of_generates
#print axioms field_mem_hamiltonian_range_iff
#print axioms hamiltonianVector_eq_zero_iff
#print axioms poissonBracket_const_left
#print axioms scalar_locallyConstant_of_zeroDifferential
#print axioms hamiltonianVector_eq_zero_iff_constant
end CannasHarness.Smooth.Ch26HamiltonianExact
