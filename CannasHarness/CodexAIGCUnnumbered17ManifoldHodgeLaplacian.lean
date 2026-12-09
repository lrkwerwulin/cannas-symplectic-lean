import CannasHarness.CodexAIGCUnnumbered17HodgeOverlap

/-! Cannas da Silva §17.1, PDF106:b006–b007 (printed 98). Star-square
and Δ*=*Δ for actual smooth real differential forms with a variable
positive metric on an oriented smooth manifold. No integration is used. -/
set_option autoImplicit false
noncomputable section

open Module
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch17ManifoldHodgeLaplacian

open Ch15ChartNaturality Ch17HodgeCovector Ch17VariableHodgeStar Ch17HodgeOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {n k l : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Equality of chart coefficients on open chart targets determines an
actual real differential form. -/
theorem form_eq_of_inChart {A B : Form E M k}
    (h : ∀ p, Set.EqOn (Form.inChart A p) (Form.inChart B p) (chartAt E p).target) : A = B := by
  funext p
  ext v
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) p
  let Di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm (chartAt E p p)
  have hm := mem_chart_source E p
  have he := DFunLike.congr_fun
    (h p ((chartAt E p).map_source hm)) (fun i => D (v i))
  let W (C : Form E M k) (q : M) : AlternatingFiber E k := C q
  change W A ((chartAt E p).symm (chartAt E p p)) (fun i => Di (D (v i))) =
    W B ((chartAt E p).symm (chartAt E p p)) (fun i => Di (D (v i))) at he
  rw [(chartAt E p).left_inv hm] at he
  have hd : (fun i => Di (D (v i))) = (show Fin k → E from v) := by
    funext i
    exact DFunLike.congr_fun (chartInverse_forwardDeriv p p hm) (v i)
  rw [hd] at he
  exact he

/-- The variable-metric star-square on actual cotangent alternating maps. -/
theorem coordinateHodgeStar_square (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (g : PositiveInnerProduct E) (A : AlternatingFiber E k) :
    coordinateHodgeStar b ((Nat.add_comm l k).trans h) (gramOfMetric b g)
      (coordinateHodgeStar b h (gramOfMetric b g) A) = ((-1 : ℝ)^(k*l)) • A := by
  obtain ⟨c,hg,ho⟩ := metric_exists_oriented_orthonormal_basis b g
  rw [coordinateHodgeStar_eq_of_orthonormal_reference b c h g hg ho,
    coordinateHodgeStar_eq_of_orthonormal_reference b c _ g hg ho, starCAM_square]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem form_inChart_smul (a : ℝ) (A : Form E M k) (p : M) :
    Form.inChart (a • A) p = a • Form.inChart A p := by
  funext y
  ext v
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem form_inChart_add (A B : Form E M k) (p : M) :
    Form.inChart (A+B) p = Form.inChart A p + Form.inChart B p := by
  funext y
  ext v
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem form_inChart_zero (p : M) :
    Form.inChart (0 : Form E M k) p = 0 := by
  funext y
  ext v
  rfl

/-- Star-square for native manifold forms in every degree, without regularity hypotheses. -/
theorem manifoldHodgeStar_square (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (h : k+l=n) (g : RiemannianMetric E M) (A : Form E M k) :
    manifoldHodgeStar b ((Nat.add_comm l k).trans h) g (manifoldHodgeStar b h g A) =
      ((-1 : ℝ)^(k*l)) • A := by
  apply form_eq_of_inChart
  intro p y hy
  rw [manifoldHodgeStar_inChart b ho _ g _ p hy]
  unfold starInChart
  rw [manifoldHodgeStar_inChart b ho _ g _ p hy, form_inChart_smul]
  exact coordinateHodgeStar_square b h (metricInChart g p y) (Form.inChart A p y)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem manifoldD_smul (a : ℝ) (A : Form E M k) :
    Form.exteriorDerivative (a • A) = a • A.exteriorDerivative := by
  funext p
  let s := (chartAt E p).target
  let y := chartAt E p p
  have hy : y ∈ s := (chartAt E p).map_source (mem_chart_source E p)
  have hs : UniqueDiffWithinAt ℝ s y := (chartAt E p).open_target.uniqueDiffOn y hy
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) p
  change (extDerivWithin (Form.inChart (a • A) p) s y).compContinuousLinearMap D =
    a • (extDerivWithin (Form.inChart A p) s y).compContinuousLinearMap D
  rw [form_inChart_smul, extDerivWithin_smul a _ hs]
  rfl

variable (b : Basis (Fin n) ℝ E) (g : RiemannianMetric E M)

private theorem manifoldStar_smul (ho : PositiveAtlas b M)
    (h : k+l=n) (a : ℝ) (A : Form E M k) :
    manifoldHodgeStar b h g (a • A) = a • manifoldHodgeStar b h g A := by
  apply form_eq_of_inChart
  intro p y hy
  rw [manifoldHodgeStar_inChart b ho h g _ p hy, form_inChart_smul]
  change starInChart b h g (a • A) p y = a • Form.inChart (manifoldHodgeStar b h g A) p y
  rw [manifoldHodgeStar_inChart b ho h g A p hy]
  unfold starInChart
  rw [form_inChart_smul]
  change coordinateHodgeStar b h _ (a • Form.inChart A p y) = a • coordinateHodgeStar b h _ _
  obtain ⟨c,hg,hc⟩ := metric_exists_oriented_orthonormal_basis b (metricInChart g p y)
  rw [coordinateHodgeStar_eq_of_orthonormal_reference b c h _ hg hc,
    coordinateHodgeStar_eq_of_orthonormal_reference b c h _ hg hc, map_smul]

private theorem manifoldStar_add (ho : PositiveAtlas b M)
    (h : k+l=n) (A B : Form E M k) :
    manifoldHodgeStar b h g (A+B) = manifoldHodgeStar b h g A + manifoldHodgeStar b h g B := by
  apply form_eq_of_inChart
  intro p y hy
  rw [manifoldHodgeStar_inChart b ho h g _ p hy, form_inChart_add]
  change starInChart b h g (A+B) p y =
    Form.inChart (manifoldHodgeStar b h g A) p y + Form.inChart (manifoldHodgeStar b h g B) p y
  rw [manifoldHodgeStar_inChart b ho h g A p hy, manifoldHodgeStar_inChart b ho h g B p hy]
  unfold starInChart
  rw [form_inChart_add]
  change coordinateHodgeStar b h _ (Form.inChart A p y + Form.inChart B p y) =
    coordinateHodgeStar b h _ _ + coordinateHodgeStar b h _ _
  obtain ⟨c,hg,hc⟩ := metric_exists_oriented_orthonormal_basis b (metricInChart g p y)
  rw [coordinateHodgeStar_eq_of_orthonormal_reference b c h _ hg hc,
    coordinateHodgeStar_eq_of_orthonormal_reference b c h _ hg hc,
    coordinateHodgeStar_eq_of_orthonormal_reference b c h _ hg hc, map_add]

private theorem manifoldStar_zero (h : k+l=n) :
    manifoldHodgeStar b h g (0 : Form E M k) = 0 := by
  funext p
  let y := chartAt E p p
  obtain ⟨c,hg,ho⟩ := metric_exists_oriented_orthonormal_basis b (metricInChart g p y)
  unfold manifoldHodgeStar starInChart
  rw [form_inChart_zero]
  change (coordinateHodgeStar b h _ 0).compContinuousLinearMap _ = _
  rw [coordinateHodgeStar_eq_of_orthonormal_reference b c h _ hg ho, map_zero]
  rfl

local notation "D" => Form.exteriorDerivative

private theorem manifoldCodiff_complement (h : k+(l+1)=n) (A : Form E M (l+1)) :
    manifoldMetricCodifferential b (by omega) g A =
      ((-1 : ℝ)^(n*(l+2)+1)) •
        manifoldHodgeStar b (show (k+1)+l=n by omega) g
          (D (manifoldHodgeStar b (show (l+1)+k=n by omega) g A)) := by
  have hk : n-(l+1)=k := by omega
  subst k
  rfl

private theorem manifoldCodiff_smul (ho : PositiveAtlas b M) (hk : k+1≤n) (a : ℝ) (A : Form E M (k+1)) :
    manifoldMetricCodifferential b hk g (a • A) = a • manifoldMetricCodifferential b hk g A := by
  let S : ℝ := (-1)^(n*(k+2)+1)
  let h₁ : (k+1)+(n-(k+1))=n := by omega
  let h₂ : ((n-(k+1))+1)+k=n := by omega
  change S • manifoldHodgeStar b h₂ g (D (manifoldHodgeStar b h₁ g (a • A))) =
    a • (S • manifoldHodgeStar b h₂ g (D (manifoldHodgeStar b h₁ g A)))
  rw [manifoldStar_smul b g ho,manifoldD_smul,manifoldStar_smul b g ho,smul_smul,smul_smul,mul_comm]

private theorem sign_codifferential_star (k l : ℕ) :
    (-1 : ℝ)^((k+(l+1))*(l+2)+1+k*(l+1)) = (-1 : ℝ)^(k+1) := by
  have h : (k+(l+1))*(l+2)+1+k*(l+1) =
      (k+1)+(2*(k*(l+1))+(l+1)*(l+2)) := by ring
  have he : Even (2*(k*(l+1))+(l+1)*(l+2)) :=
    ((show Even (2 : ℕ) from by decide).mul_right _).add (Nat.even_mul_succ_self (l+1))
  rw [h,pow_add,he.neg_one_pow,mul_one]

private theorem sign_d_star (k l : ℕ) :
    (-1 : ℝ)^(((k+1)+l)*(k+2)+1+(l+1)*k) = (-1 : ℝ)^(k+1) := by
  have h : ((k+1)+l)*(k+2)+1+(l+1)*k =
      (k+1)+((k+1)*(k+2)+2*(l*(k+1))) := by ring
  have he : Even ((k+1)*(k+2)+2*(l*(k+1))) :=
    (Nat.even_mul_succ_self (k+1)).add ((show Even (2 : ℕ) from by decide).mul_right _)
  rw [h,pow_add,he.neg_one_pow,mul_one]

private theorem double_sign (j : ℕ) : (-1 : ℝ)^j * (-1 : ℝ)^j = 1 := by
  rw [← sq, ← pow_mul, Nat.mul_comm j 2, pow_mul, neg_one_sq, one_pow]

def manifoldHodgeLaplacian :
    (q : ℕ) → q ≤ n → Form E M q → Form E M q
  | 0, _, A => if h : 1 ≤ n then manifoldMetricCodifferential b h g (D A) else 0
  | q+1, hq, A => D (manifoldMetricCodifferential b hq g A) +
      if h : q+2 ≤ n then manifoldMetricCodifferential b h g (D A) else 0

theorem manifoldLaplacian_zero_eq (hn : 1 ≤ n) (A : Form E M 0) :
    manifoldHodgeLaplacian b g 0 (Nat.zero_le n) A = manifoldMetricCodifferential b hn g (D A) := by
  simp [manifoldHodgeLaplacian,hn]

theorem manifoldLaplacian_positive_eq (hn : k+2 ≤ n)
    (A : Form E M (k+1)) :
    manifoldHodgeLaplacian b g (k+1) (by omega) A =
      D (manifoldMetricCodifferential b (by omega) g A) + manifoldMetricCodifferential b hn g (D A) := by
  simp [manifoldHodgeLaplacian,hn]

variable (ho : PositiveAtlas b M)
include ho

/-- First adjacent-degree identity in the actual real manifold form complex:
δ applied after star is (-1)^(k+1) times star applied after d. -/
theorem manifoldCodifferential_star (h : k+(l+1)=n) (A : Form E M k) :
    manifoldMetricCodifferential b (by omega) g (manifoldHodgeStar b h g A) =
      ((-1 : ℝ)^(k+1)) • manifoldHodgeStar b (show (k+1)+l=n by omega) g (D A) := by
  rw [manifoldCodiff_complement b g h,
    show manifoldHodgeStar b (show (l+1)+k=n by omega) g (manifoldHodgeStar b h g A) =
      ((-1 : ℝ)^(k*(l+1))) • A from manifoldHodgeStar_square b ho h g A,
    manifoldD_smul, manifoldStar_smul b g ho, smul_smul, ← pow_add]
  subst n
  rw [sign_codifferential_star]

/-- Second adjacent-degree identity in the actual real manifold form complex:
d applied after star is (-1)^(k+1) times star applied after δ on degree k+1. -/
theorem manifoldD_star (h : (k+1)+l=n) (A : Form E M (k+1)) :
    D (manifoldHodgeStar b h g A) =
      ((-1 : ℝ)^(k+1)) •
        manifoldHodgeStar b (show k+(l+1)=n by omega) g (manifoldMetricCodifferential b (by omega) g A) := by
  have hh : manifoldHodgeStar b (show k+(l+1)=n by omega) g (manifoldMetricCodifferential b (by omega) g A) =
      ((-1 : ℝ)^(k+1)) • D (manifoldHodgeStar b h g A) := by
    rw [manifoldCodiff_complement b g (show l+(k+1)=n by omega), manifoldStar_smul b g ho,
      show manifoldHodgeStar b (show k+(l+1)=n by omega) g
          (manifoldHodgeStar b (show (l+1)+k=n by omega) g (D (manifoldHodgeStar b h g A))) =
        ((-1 : ℝ)^((l+1)*k)) • D (manifoldHodgeStar b h g A) from
        manifoldHodgeStar_square b ho (show (l+1)+k=n by omega) g _,
      smul_smul, ← pow_add]
    subst n
    rw [sign_d_star]
  rw [hh,smul_smul,double_sign,one_smul]

private theorem D_manifoldCodifferential_star
    (h : k+(l+1)=n) (A : Form E M k) :
    D (manifoldMetricCodifferential b (by omega) g (manifoldHodgeStar b h g A)) =
      manifoldHodgeStar b h g (manifoldMetricCodifferential b (by omega) g (D A)) := by
  rw [manifoldCodifferential_star b g ho h, manifoldD_smul,
    manifoldD_star b g ho (show (k+1)+l=n by omega), smul_smul,double_sign,one_smul]

private theorem manifoldCodifferential_manifoldD_star
    (h : (k+1)+l=n) (A : Form E M (k+1)) :
    manifoldMetricCodifferential b (by omega) g (D (manifoldHodgeStar b h g A)) =
      manifoldHodgeStar b h g (D (manifoldMetricCodifferential b (by omega) g A)) := by
  rw [manifoldD_star b g ho h, manifoldCodiff_smul b g ho,
    manifoldCodifferential_star b g ho (show k+(l+1)=n by omega), smul_smul,double_sign,one_smul]

/-- The second exercise: the actual variable-metric Laplacian commutes with the actual
Hodge star on real differential form sections, including degrees 0 and n.
At these endpoints the absent term is the one omitted by the native degree boundary. -/
theorem manifoldHodgeLaplacian_star (h : k+l=n) (A : Form E M k) :
    manifoldHodgeLaplacian b g l (by omega) (manifoldHodgeStar b h g A) =
      manifoldHodgeStar b h g (manifoldHodgeLaplacian b g k (by omega) A) := by
  cases k with
  | zero =>
    cases l with
    | zero =>
      have hn : n = 0 := by omega
      subst n
      simp only [manifoldHodgeLaplacian, show ¬ 1 ≤ (0 : ℕ) by decide, dite_false, manifoldStar_zero]
    | succ l =>
      have h1 : 1 ≤ n := by omega
      have h2 : ¬ l+2 ≤ n := by omega
      rw [manifoldLaplacian_zero_eq b g h1]
      simp only [manifoldHodgeLaplacian, h2, dite_false, add_zero]
      exact D_manifoldCodifferential_star b g ho h A
  | succ k =>
    cases l with
    | zero =>
      have h1 : 1 ≤ n := by omega
      have h2 : ¬ k+2 ≤ n := by omega
      rw [manifoldLaplacian_zero_eq b g h1]
      simp only [manifoldHodgeLaplacian,h2,dite_false,add_zero]
      exact manifoldCodifferential_manifoldD_star b g ho h A
    | succ l =>
      rw [manifoldLaplacian_positive_eq b g (k := l) (by omega),
        manifoldLaplacian_positive_eq b g (k := k) (by omega), manifoldStar_add b g ho,
        D_manifoldCodifferential_star b g ho h, manifoldCodifferential_manifoldD_star b g ho h]
      exact add_comm _ _



omit ho in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem form_zero_isSmooth : (0 : Form E M k).IsSmooth := by
  intro p
  rw [form_inChart_zero]
  exact contDiffOn_const

omit ho in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem form_add_isSmooth (A B : Form E M k) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (A+B).IsSmooth := by
  intro p
  rw [form_inChart_add]
  exact (hA p).add (hB p)

/-- The actual global Δ acts on smooth forms. The regularity assumption
is exactly V61's actual chartwise Gram coefficient smoothness. -/
theorem manifoldHodgeLaplacian_isSmooth (hg : MetricCoefficientsSmooth b g) (hk : k≤n)
    (A : Form E M k) (hA : A.IsSmooth) : (manifoldHodgeLaplacian b g k hk A).IsSmooth := by
  cases k with
  | zero =>
    by_cases h : 1≤n
    · rw [manifoldLaplacian_zero_eq b g h]
      exact manifoldMetricCodifferential_isSmooth b ho h g hg _ (realExteriorDerivative_isSmooth _ hA)
    · simp only [manifoldHodgeLaplacian,h,dite_false]
      exact form_zero_isSmooth
  | succ k =>
    by_cases h : k+2≤n
    · rw [manifoldLaplacian_positive_eq b g h]
      exact form_add_isSmooth _ _
        (realExteriorDerivative_isSmooth _ (manifoldMetricCodifferential_isSmooth b ho hk g hg _ hA))
        (manifoldMetricCodifferential_isSmooth b ho h g hg _ (realExteriorDerivative_isSmooth _ hA))
    · simp only [manifoldHodgeLaplacian,h,dite_false,add_zero]
      exact realExteriorDerivative_isSmooth _ (manifoldMetricCodifferential_isSmooth b ho hk g hg _ hA)

abbrev SmoothRealForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (q : ℕ) := {A : Form E M q // A.IsSmooth}

def smoothManifoldStar (hg : MetricCoefficientsSmooth b g) (h : k+l=n)
    (A : SmoothRealForm E M k) : SmoothRealForm E M l :=
  ⟨manifoldHodgeStar b h g A.1, manifoldHodgeStar_isSmooth b ho h g hg A.1 A.2⟩

def smoothManifoldLaplacian (hg : MetricCoefficientsSmooth b g) (hk : k≤n)
    (A : SmoothRealForm E M k) : SmoothRealForm E M k :=
  ⟨manifoldHodgeLaplacian b g k hk A.1, manifoldHodgeLaplacian_isSmooth b g ho hg hk A.1 A.2⟩

/-- Literal operator equality on smooth differential form spaces, in
all degrees, for the actual variable metric and oriented atlas. -/
theorem smoothManifoldLaplacian_star (hg : MetricCoefficientsSmooth b g) (h : k+l=n) :
    (smoothManifoldLaplacian b g ho hg (show l≤n by omega)) ∘ smoothManifoldStar b g ho hg h =
      smoothManifoldStar b g ho hg h ∘ smoothManifoldLaplacian b g ho hg (show k≤n by omega) := by
  funext A
  apply Subtype.ext
  exact manifoldHodgeLaplacian_star b g ho h A.1

#print axioms form_eq_of_inChart
#print axioms coordinateHodgeStar_square
#print axioms manifoldHodgeStar_square
#print axioms manifoldCodifferential_star
#print axioms manifoldD_star
#print axioms manifoldHodgeLaplacian
#print axioms manifoldHodgeLaplacian_star
#print axioms manifoldHodgeLaplacian_isSmooth
#print axioms smoothManifoldLaplacian_star

end CannasHarness.Smooth.Ch17ManifoldHodgeLaplacian
