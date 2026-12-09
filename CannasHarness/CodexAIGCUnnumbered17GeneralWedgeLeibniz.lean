import CannasHarness.CodexAIGCUnnumbered17WedgeAssociativity
/-! Cannas da Silva §17.1, PDF107:b001. The actual smooth real exterior
derivative satisfies graded Leibniz in all degrees. This discharges the
Leibniz premise of the integrated Hodge adjoint; Stokes remains explicit. -/

set_option autoImplicit false
noncomputable section
open Module Equiv Set
open scoped BigOperators Manifold ContDiff
namespace CannasHarness.Smooth.Ch17GeneralWedgeLeibniz
open Ch17HodgeCovector Ch17HodgeStar Ch17IntegratedAdjoint Ch17CoordinateWedge
  Ch17WedgeCombinatorics Ch17WedgeLeibniz
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n k l : ℕ}

private def coordCLM (b : Basis (Fin n) ℝ E) (i : Fin n) : E →L[ℝ] ℝ :=
  (b.coord i).toContinuousLinearMap

private theorem linear_expansion (b : Basis (Fin n) ℝ E)
    (H : E →L[ℝ] AlternatingFiber E k) (x : E) :
    (∑ i, coordCLM b i x • H (b i)) = H x := by
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul]
  rfl

private theorem wedgeCAM_sum_left {ι : Type*} [Fintype ι] (b : Basis (Fin n) ℝ E)
    (A : ι → AlternatingFiber E k) (B : AlternatingFiber E l) :
    wedgeCAM b (∑ i, A i) B = ∑ i, wedgeCAM b (A i) B := by
  change wedgeCAMCLM b (∑ i, A i) B = ∑ i, wedgeCAMCLM b (A i) B
  rw [map_sum, sum_apply]

private theorem wedgeCAM_sum_right {ι : Type*} [Fintype ι] (b : Basis (Fin n) ℝ E)
    (A : AlternatingFiber E k) (B : ι → AlternatingFiber E l) :
    wedgeCAM b A (∑ i, B i) = ∑ i, wedgeCAM b A (B i) :=
  map_sum (wedgeCAMCLM b A) _ _

private def reorderCAM {p q : ℕ} (h : p = q) (A : AlternatingFiber E p) :
    AlternatingFiber E q := h ▸ A

omit [FiniteDimensional ℝ E] in
private theorem reorderCAM_apply {p q : ℕ} (h : p = q) (A : AlternatingFiber E p)
    (v : Fin q → E) : reorderCAM h A v = A (v ∘ finCongr h) := by
  cases h
  rfl

private theorem alt_expansion (b : Basis (Fin n) ℝ E)
    (H : E →L[ℝ] AlternatingFiber E k) :
    ContinuousAlternatingMap.alternatizeUncurryFin H =
      ∑ i, reorderCAM (Nat.add_comm 1 k)
        (wedgeCAM b (degreeOne (coordCLM b i)) (H (b i))) := by
  ext v
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [ContinuousAlternatingMap.sum_apply, reorderCAM_apply, wedgeCAM_one_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← linear_expansion b H (v i)]
  simp [Finset.smul_sum, smul_eq_mul]

#print axioms alt_expansion

private theorem wedge_reorder_left {p q : ℕ} (b : Basis (Fin n) ℝ E) (h : p=q)
    (A : AlternatingFiber E p) (B : AlternatingFiber E l) (v : Fin (q+l) → E) :
    wedgeCAM b (reorderCAM h A) B v =
      wedgeCAM b A B (v ∘ finCongr (congrArg (· + l) h)) := by
  cases h
  rfl

private theorem wedge_reorder_right {p q : ℕ} (b : Basis (Fin n) ℝ E) (h : p=q)
    (A : AlternatingFiber E k) (B : AlternatingFiber E p) (v : Fin (k+q) → E) :
    wedgeCAM b A (reorderCAM h B) v =
      wedgeCAM b A B (v ∘ finCongr (congrArg (k + ·) h)) := by
  cases h
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem comp_finCongr {a b c : ℕ} (v : Fin c → E) (h : a=b) (g : b=c) :
    (v ∘ finCongr g) ∘ finCongr h = v ∘ finCongr (h.trans g) := by
  cases h
  cases g
  rfl

private theorem move_degreeOne (b : Basis (Fin n) ℝ E) (u : E →L[ℝ] ℝ)
    (A : AlternatingFiber E k) (B : AlternatingFiber E l) (v : Fin (1+(k+l)) → E) :
    wedgeCAM b (degreeOne u) (wedgeCAM b A B) v =
      ((-1 : ℝ)^k) • wedgeCAM b A (wedgeCAM b (degreeOne u) B)
        (v ∘ finCongr (show k+(1+l)=1+(k+l) by omega)) := by
  have h := (wedgeCAM_assoc_apply b (degreeOne u) A B
    (v ∘ finCongr (Nat.add_assoc 1 k l))).symm
  rw [comp_finCongr] at h
  rw [show v ∘ finCongr ((Nat.add_assoc 1 k l).symm.trans (Nat.add_assoc 1 k l)) = v by rfl] at h
  rw [h]
  have hcomm : wedgeCAM b (degreeOne u) A =
      ((-1 : ℝ)^k) • reorderCAM (Nat.add_comm k 1) (wedgeCAM b A (degreeOne u)) := by
    ext z
    rw [ContinuousAlternatingMap.smul_apply, reorderCAM_apply, wedgeCAM_gradedComm_apply]
    have hcast : ((↑(((-1 : ℤˣ)^k)) : ℤ) : ℝ) = (-1 : ℝ)^k := by
      calc
        _ = ((((-1 : ℤˣ).val ^ k : ℤ)) : ℝ) :=
          congrArg (fun z : ℤ => (z : ℝ)) (Units.val_pow_eq_pow_val (-1 : ℤˣ) k)
        _ = _ := by
          rw [Int.cast_pow]
          simp [Units.val_neg]
    simp only [one_mul, Units.smul_def, zsmul_eq_mul, smul_eq_mul, hcast]
  have hsmul (r : ℝ) (D : AlternatingFiber E (1+k)) : wedgeCAM b (r • D) B = r • wedgeCAM b D B :=
    map_smul ((wedgeCAMCLM b).flip B) r D
  rw [hcomm, hsmul, ContinuousAlternatingMap.smul_apply, wedge_reorder_left,
    wedgeCAM_assoc_apply, comp_finCongr, comp_finCongr]

private theorem alt_wedge_left (b : Basis (Fin n) ℝ E)
    (H : E →L[ℝ] AlternatingFiber E k) (B : AlternatingFiber E l)
    (v : Fin ((k+l)+1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin (((wedgeCAMCLM b).flip B).comp H) v =
      wedgeCAM b (ContinuousAlternatingMap.alternatizeUncurryFin H) B
        (v ∘ finCongr (show (k+1)+l=(k+l)+1 by omega)) := by
  rw [alt_expansion b (((wedgeCAMCLM b).flip B).comp H), alt_expansion b H, wedgeCAM_sum_left]
  simp only [ContinuousAlternatingMap.sum_apply, reorderCAM_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, wedgeCAMCLM_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [wedge_reorder_left, wedgeCAM_assoc_apply, comp_finCongr, comp_finCongr]

private theorem alt_wedge_right (b : Basis (Fin n) ℝ E)
    (A : AlternatingFiber E k) (H : E →L[ℝ] AlternatingFiber E l)
    (v : Fin ((k+l)+1) → E) :
    ContinuousAlternatingMap.alternatizeUncurryFin ((wedgeCAMCLM b A).comp H) v =
      ((-1 : ℝ)^k) • wedgeCAM b A (ContinuousAlternatingMap.alternatizeUncurryFin H)
        (v ∘ finCongr (show k+(l+1)=(k+l)+1 by omega)) := by
  rw [alt_expansion b ((wedgeCAMCLM b A).comp H), alt_expansion b H, wedgeCAM_sum_right]
  simp only [ContinuousAlternatingMap.sum_apply, reorderCAM_apply, ContinuousLinearMap.comp_apply,
    wedgeCAMCLM_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [move_degreeOne, wedge_reorder_right, comp_finCongr, comp_finCongr]

/-- The full native graded exterior Leibniz rule, before manifold gluing. -/
theorem extDerivWithin_wedgeCAM_graded_apply (b : Basis (Fin n) ℝ E)
    (A : E → AlternatingFiber E k) (B : E → AlternatingFiber E l)
    {s : Set E} {x : E} (hA : DifferentiableWithinAt ℝ A s x)
    (hB : DifferentiableWithinAt ℝ B s x) (hs : UniqueDiffWithinAt ℝ s x)
    (v : Fin ((k+l)+1) → E) :
    extDerivWithin (fun y => wedgeCAM b (A y) (B y)) s x v =
      wedgeCAM b (extDerivWithin A s x) (B x)
          (v ∘ finCongr (show (k+1)+l=(k+l)+1 by omega)) +
        ((-1 : ℝ)^k) • wedgeCAM b (A x) (extDerivWithin B s x)
          (v ∘ finCongr (show k+(l+1)=(k+l)+1 by omega)) := by
  have h : fderivWithin ℝ (fun y => wedgeCAM b (A y) (B y)) s x =
      ((wedgeCAMCLM b).flip (B x)).comp (fderivWithin ℝ A s x) +
      (wedgeCAMCLM b (A x)).comp (fderivWithin ℝ B s x) := by
    apply ContinuousLinearMap.ext
    intro z
    exact fderivWithin_wedgeCAM b A B hA hB hs z
  change ContinuousAlternatingMap.alternatizeUncurryFin _ v = _
  rw [h, ContinuousAlternatingMap.alternatizeUncurryFin_add, ContinuousAlternatingMap.add_apply]
  rw [alt_wedge_left, alt_wedge_right]
  rfl

#print axioms alt_wedge_left
#print axioms alt_wedge_right
#print axioms extDerivWithin_wedgeCAM_graded_apply

section Manifold

open Ch17HodgeOverlap Ch17ManifoldHodgeLaplacian Ch17VariableHodgeStar
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem inChart_smul (a : ℝ) (A : Form E M k) (p : M) :
    Form.inChart (a • A) p = a • Form.inChart A p := by
  funext y
  ext v
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem inChart_add (A B : Form E M k) (p : M) :
    Form.inChart (A+B) p = Form.inChart A p + Form.inChart B p := by
  funext y
  ext v
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem inChart_regrade_apply {j q : ℕ} (h : j=q) (A : Form E M j)
    (p : M) (y : E) (v : Fin q → E) :
    Form.inChart (regradeForm h A) p y v = Form.inChart A p y (v ∘ finCongr h) := by
  cases h
  rfl

/-- The full graded Leibniz rule on actual real manifold forms, in all degrees. -/
theorem formExteriorDerivative_wedge (b : Basis (Fin n) ℝ E) (A : Form E M k) (B : Form E M l)
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (formWedge b A B).exteriorDerivative =
      formWedgeTo b (show (k+1)+l=(k+l)+1 by omega) A.exteriorDerivative B +
      ((-1 : ℝ)^k) • formWedgeTo b (show k+(l+1)=(k+l)+1 by omega) A B.exteriorDerivative := by
  apply form_eq_of_inChart
  intro p y hy
  ext v
  rw [realExteriorDerivative_inChart _ (formWedge_isSmooth b A B hA hB) p hy,
    extDerivWithin_congr' (fun z _ => formWedge_inChart b A B p z) hy]
  let s := (chartAt E p).target
  have hA' : DifferentiableWithinAt ℝ (Form.inChart A p) s y :=
    (hA p).differentiableOn (by simp) y hy
  have hB' : DifferentiableWithinAt ℝ (Form.inChart B p) s y :=
    (hB p).differentiableOn (by simp) y hy
  have hs : UniqueDiffWithinAt ℝ s y := (chartAt E p).open_target.uniqueDiffOn y hy
  rw [extDerivWithin_wedgeCAM_graded_apply b _ _ hA' hB' hs, inChart_add, inChart_smul]
  change _ = Form.inChart (formWedgeTo b _ A.exteriorDerivative B) p y v +
    ((-1 : ℝ)^k) • Form.inChart (formWedgeTo b _ A B.exteriorDerivative) p y v
  rw [formWedgeTo, formWedgeTo, inChart_regrade_apply, inChart_regrade_apply,
    formWedge_inChart, formWedge_inChart, realExteriorDerivative_inChart _ hA p hy,
    realExteriorDerivative_inChart _ hB p hy]

/-- The former top-degree Leibniz premise is now a theorem in every dimension. -/
theorem topGradedLeibniz_all (b : Basis (Fin n) ℝ E) : TopGradedLeibniz (M := M) b := by
  intro k l h A B hA hB
  subst n
  rw [formExteriorDerivative_wedge b A B hA hB]
  let q := (k+l)+1
  let r := k+(l+1)
  have hqr : q=r := by omega
  have he {j : ℕ} (h : j=q) (C : Form E M j) :
      regradeForm hqr (regradeForm h C) = regradeForm (h.trans hqr) C := by
    revert hqr
    cases h
    intro hqr
    rfl
  have hsum (P Q : Form E M q) (a : ℝ) :
      regradeForm hqr (P+a • Q) = regradeForm hqr P + a • regradeForm hqr Q := by
    unfold regradeForm
    -- The degree equality rewrites the family of real forms, hence its operations.
    generalize q = q' at hqr P Q
    cases hqr
    rfl
  rw [hsum]
  unfold formWedgeTo
  rw [he, he]

/-- The integrated adjoint in any dimension, with only the actual Stokes premise. -/
theorem integratedHodgePairing_adjoint_of_stokes (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (h : k+(l+1)=n) (g : RiemannianMetric E M) (hg : MetricCoefficientsSmooth b g)
    (I : TopFormIntegral E M n) (hI : VanishesOnExactTop I)
    (A : Form E M k) (B : Form E M (k+1)) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    integratedHodgePairing b (show (k+1)+l=n by omega) g I A.exteriorDerivative B =
      integratedHodgePairing b h g I A (manifoldMetricCodifferential b (by omega) g B) :=
  integratedHodgePairing_adjoint b ho h g hg I hI (topGradedLeibniz_all b) A B hA hB

#print axioms formExteriorDerivative_wedge
#print axioms topGradedLeibniz_all
#print axioms integratedHodgePairing_adjoint_of_stokes
end Manifold

end CannasHarness.Smooth.Ch17GeneralWedgeLeibniz
