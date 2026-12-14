import CannasHarness.Chapter19ActualAffinePrintedCoordinates
import CannasHarness.Chapter19ActualAffineMaximalForward

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Matrix Module
open scoped ContDiff Topology BigOperators Matrix
open CannasHarness.Smooth.Ch19ActualAffine

namespace CannasRawAffineVelocity
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
private def rawMatrix (b : Basis ι ℝ E) (A : E → E →L[ℝ] ℝ) (x : E) : Matrix ι ι ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun y : E => A y (b i)) x (b j) -
    fderiv ℝ (fun y : E => A y (b j)) x (b i)

omit [FiniteDimensional ℝ E] in
private def rawBookPath (U : Set E) (P : E → ℝ) (A : E → E →L[ℝ] ℝ)
    (a c : ℝ) (γ : ℝ → E) : Prop :=
  MapsTo γ (Icc a c) U ∧ ContDiffOn ℝ ∞ γ (Icc a c) ∧
    ∀ t ∈ Ioo a c,
      let v := fun s => derivWithin γ (Icc a c) s
      HasDerivWithinAt (fun s => fderiv ℝ (fun w : E => P (γ s) + A (γ s) w) (v s))
        (fderiv ℝ (fun y : E => P y + A y (v t)) (γ t)) (Icc a c) t

omit [FiniteDimensional ℝ E] in
private theorem raw_path_iff {U : Set E} {P : E → ℝ} {A : E → E →L[ℝ] ℝ}
    {a c : ℝ} {γ : ℝ → E} : rawBookPath U P A a c γ ↔ BookPath U P A a c γ :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.inChart,h.smooth,h.euler⟩⟩

theorem literal_matrix_and_first_order (b : Basis ι ℝ E)
    {U : Set E} {P : E → ℝ} {A : E → E →L[ℝ] ℝ} (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ P U) (hA : ContDiffOn ℝ ∞ A U)
    (hdet : ∀ x ∈ U, (rawMatrix b A x).det ≠ 0)
    {a c : ℝ} (hac : a < c) {γ : ℝ → E} (hγ : rawBookPath U P A a c γ) :
    ∀ t ∈ Icc a c, ∀ j : ι, b.repr (derivWithin γ (Icc a c) t) j =
      ∑ i : ι, ((rawMatrix b A (γ t))⁻¹) j i * fderiv ℝ P (γ t) (b i) := by
  have hn := printedSkew_nonsingular b hU hA hdet
  intro t ht j
  have hg := (bookPath_iff_fieldPath hU hP hA hn hac).mp (raw_path_iff.mp hγ)
  rw [(hg.derivative t ht).derivWithin (uniqueDiffOn_Icc hac t ht)]
  have hx := hg.inChart ht
  exact bookField_original_components b P
    (((hA _ hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) (hdet _ hx) j

theorem literal_position_only_local_trajectory (b : Basis ι ℝ E)
    {U : Set E} {P : E → ℝ} {A : E → E →L[ℝ] ℝ} (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ P U) (hA : ContDiffOn ℝ ∞ A U)
    (hdet : ∀ x ∈ U, (rawMatrix b A x).det ≠ 0) (a : ℝ) {p : E} (hp : p ∈ U) :
    ∃ r > (0 : ℝ), ∃ γ : ℝ → E, γ a = p ∧ rawBookPath U P A (a-r) (a+r) γ ∧
      ∀ s > (0 : ℝ), ∀ η : ℝ → E, η a = p → rawBookPath U P A (a-s) (a+s) η →
        η =ᶠ[𝓝 a] γ := by
  obtain ⟨r,hr,γ,h₀,hγ,hu⟩ :=
    original_affine_local_book_path hU hP hA (printedSkew_nonsingular b hU hA hdet) a hp
  exact ⟨r,hr,γ,h₀,raw_path_iff.mpr hγ,fun s hs η he H => hu s hs η he (raw_path_iff.mp H)⟩

theorem literal_finite_endpoints_on_one_actual_trajectory (b : Basis ι ℝ E)
    {U : Set E} {P : E → ℝ} {A : E → E →L[ℝ] ℝ} (hU : IsOpen U)
    (hP : ContDiffOn ℝ ∞ P U) (hA : ContDiffOn ℝ ∞ A U)
    (hdet : ∀ x ∈ U, (rawMatrix b A x).det ≠ 0) (a : ℝ) {p : E} (hp : p ∈ U) :
    ∃ D : Set ℝ, ∃ ζ : ℝ → E,
      a ∈ D ∧ OrdConnected D ∧ MapsTo ζ D U ∧ ContDiffOn ℝ ∞ ζ D ∧ ζ a = p ∧
      (∀ t ∈ D, ∃ w : E, HasDerivWithinAt ζ w D t ∧
        ∀ j : ι, b.repr w j = ∑ i : ι, ((rawMatrix b A (ζ t))⁻¹) j i * fderiv ℝ P (ζ t) (b i)) ∧
      ∀ c > a, ∀ q : E, (∃ γ : ℝ → E, γ a = p ∧ γ c = q ∧ rawBookPath U P A a c γ) ↔
        c ∈ D ∧ ζ c = q := by
  let X := bookField P A
  obtain ⟨ha,ho,hm,hs,h₀,hd,he⟩ :=
    original_affine_maximal_forward_endpoint hU hP hA (printedSkew_nonsingular b hU hA hdet) a hp
  refine ⟨forwardDomain U X a p,forwardEval U X a p,ha,ho,hm,hs,h₀,?_,?_⟩
  · intro t ht
    let x := forwardEval U X a p t
    have hx := hm ht
    refine ⟨X x,hd t ht,fun j => ?_⟩
    exact bookField_original_components b P
      (((hA _ hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) (hdet _ hx) j
  · intro c hc q
    exact (exists_congr (fun _ => Iff.rfl.and (Iff.rfl.and raw_path_iff))).trans (he c hc q)

omit [DecidableEq ι] in
theorem literal_scalar_inputs (b : Basis ι ℝ E) (f : ι → E → ℝ) (P : E → ℝ)
    {U : Set E} (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) :
    ∃ A : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ A U ∧
      (∀ x v, P x + A x v = P x + ∑ i : ι, f i x * b.repr v i) ∧
      ∀ x, rawMatrix b A x = Matrix.of (fun i j =>
        fderiv ℝ (f i) x (b j) - fderiv ℝ (f j) x (b i)) :=
  ⟨basisAffineCovector b f,basisAffineCovector_contDiffOn b f hf,
    fun x v => congrArg (fun c => P x + c) (basisAffineCovector_apply b f x v),
    printedSkew_from_scalar_coefficients b f⟩

#print axioms literal_scalar_inputs
#print axioms literal_matrix_and_first_order
#print axioms literal_position_only_local_trajectory
#print axioms literal_finite_endpoints_on_one_actual_trajectory

end CannasRawAffineVelocity
