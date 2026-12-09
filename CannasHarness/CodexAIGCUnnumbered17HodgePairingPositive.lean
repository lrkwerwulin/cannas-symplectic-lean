import CannasHarness.CodexAIGCUnnumbered17WedgeCombinatorics
import CannasHarness.CodexAIGCUnnumbered17TopIntegralPositivity
/-! Cannas da Silva §17.1, PDF107:b001: symmetry and strict
positive definiteness of the actual compact integrated Hodge pairing. -/

set_option autoImplicit false
noncomputable section
open Module Equiv TensorProduct Set MeasureTheory
open scoped BigOperators Manifold ContDiff Matrix
namespace CannasHarness.Smooth.Ch17HodgePositivity
open Ch17HodgeCovector Ch17HodgeStar Ch17IntegratedAdjoint Ch17CoordinateWedge
 Ch17WedgeCombinatorics Ch17VariableHodgeStar Ch17HodgeOverlap
 Ch17TopFormChartIntegral Ch17TopFormPartition Ch17CompactTopIntegral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [FiniteDimensional ℝ E] {n k l : ℕ}

private def multiDual {ι : Type*} [Fintype ι] (g : E →ₗ[ℝ] Module.Dual ℝ E)
    (u : ι → E) : MultilinearMap ℝ (fun _ : ι => E) ℝ :=
  (MultilinearMap.mkPiAlgebra ℝ ι ℝ).compLinearMap (g ∘ u)

omit [FiniteDimensional ℝ E] in
private theorem multiDual_apply {ι : Type*} [Fintype ι] (g : E →ₗ[ℝ] Module.Dual ℝ E)
    (u v : ι → E) : multiDual g u v = ∏ i, g (u i) (v i) := rfl

omit [FiniteDimensional ℝ E] in
private theorem multiDual_alt_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : E →ₗ[ℝ] Module.Dual ℝ E) (u v : ι → E) :
    (multiDual g u).alternatization v = (Matrix.of fun i j => g (u j) (v i)).det := by
  rw [MultilinearMap.alternatization_apply, Matrix.det_apply]
  rfl

private theorem exterior_ιMulti_eq_alt (b : Basis (Fin n) ℝ E) (u : Fin k → E) :
    (exteriorEquivCAM b k (exteriorPower.ιMulti ℝ k u)).toAlternatingMap =
      (multiDual b.toDual u).alternatization := by
  ext v
  rw [multiDual_alt_apply, ← exteriorPairing_decomposable,
    ← exteriorEquivCAM_apply_pairing b b.toDual b.coe_toDual_self]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem dualMultilinear_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : E →ₗ[ℝ] Module.Dual ℝ E) (u : ι → E) (w : κ → E) :
    (LinearMap.mul' ℝ ℝ).compMultilinearMap
      ((multiDual g u).domCoprod (multiDual g w)) = multiDual g (Sum.elim u w) := by
  ext v
  simp [MultilinearMap.domCoprod_apply, multiDual_apply, Fintype.prod_sum_type]

omit [FiniteDimensional ℝ E] in
private theorem alt_append_apply (g : E →ₗ[ℝ] Module.Dual ℝ E) (u : Fin k → E)
    (w : Fin l → E) (v : Fin (k+l) → E) :
    (multiDual g (Sum.elim u w)).alternatization (v ∘ finSumFinEquiv) =
      (multiDual g (Fin.append u w)).alternatization v := by
  classical
  rw [MultilinearMap.alternatization_apply, MultilinearMap.alternatization_apply]
  apply Fintype.sum_equiv finSumFinEquiv.permCongr
  intro σ
  simp only [Equiv.Perm.sign_permCongr, MultilinearMap.domDomCongr_apply, multiDual_apply]
  congr 1
  apply Fintype.prod_equiv finSumFinEquiv
  intro i
  cases i <;> simp [Equiv.permCongr_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private theorem wedge_ιMulti_eval (b : Basis (Fin n) ℝ E) (u : Fin k → E) (w : Fin l → E)
    (v : Fin (k+l) → E) :
    wedgeCAM b (exteriorEquivCAM b k (exteriorPower.ιMulti ℝ k u))
      (exteriorEquivCAM b l (exteriorPower.ιMulti ℝ l w)) v =
    exteriorEquivCAM b (k+l) (exteriorPower.ιMulti ℝ (k+l) (Fin.append u w)) v := by
  rw [wedgeCAM_apply, exterior_ιMulti_eq_alt, exterior_ιMulti_eq_alt,
    ← MultilinearMap.domCoprod_alternization]
  have h := LinearMap.compMultilinearMap_alternatization (LinearMap.mul' ℝ ℝ)
    ((multiDual b.toDual u).domCoprod (multiDual b.toDual w))
  have hh := DFunLike.congr_fun h (v ∘ finSumFinEquiv)
  rw [dualMultilinear_sum] at hh
  have hw := DFunLike.congr_fun (exterior_ιMulti_eq_alt b (Fin.append u w)) v
  change _ = (exteriorEquivCAM b (k+l) (exteriorPower.ιMulti ℝ (k+l) (Fin.append u w))).toAlternatingMap v
  rw [hw]
  exact hh.symm.trans (alt_append_apply b.toDual u w v)

#print axioms wedge_ιMulti_eval

/-- Native signed-shuffle multiplication agrees with the product in the
genuine exterior algebra under covector encoding. -/
theorem exteriorEquivCAM_wedge_mul (b : Basis (Fin n) ℝ E)
    (X : Wedge k E) (Y : Wedge l E) :
    (((exteriorEquivCAM b (k+l)).symm
      (wedgeCAM b (exteriorEquivCAM b k X) (exteriorEquivCAM b l Y))) :
      ExteriorAlgebra ℝ E) = (X : ExteriorAlgebra ℝ E) * (Y : ExteriorAlgebra ℝ E) := by
  let L : Wedge k E →ₗ[ℝ] Wedge l E →ₗ[ℝ] ExteriorAlgebra ℝ E :=
    LinearMap.mk₂ ℝ (fun X Y =>
      (((exteriorEquivCAM b (k+l)).symm
        (wedgeCAMCLM b (exteriorEquivCAM b k X) (exteriorEquivCAM b l Y))) :
        ExteriorAlgebra ℝ E))
      (by intros; simp [-wedgeCAMCLM_apply])
      (by intros; simp [-wedgeCAMCLM_apply])
      (by intros; simp [-wedgeCAMCLM_apply])
      (by intros; simp [-wedgeCAMCLM_apply])
  let R : Wedge k E →ₗ[ℝ] Wedge l E →ₗ[ℝ] ExteriorAlgebra ℝ E :=
    LinearMap.mk₂ ℝ (fun X Y => (X : ExteriorAlgebra ℝ E) * (Y : ExteriorAlgebra ℝ E))
      (by intros; simp [add_mul])
      (by intros; simp [Algebra.smul_mul_assoc])
      (by intros; simp [mul_add])
      (by intros; simp [Algebra.mul_smul_comm])
  have hlr : L = R := by
    apply (b.exteriorPower k).ext
    intro I
    apply (b.exteriorPower l).ext
    intro J
    change (((exteriorEquivCAM b (k+l)).symm
      (wedgeCAM b (exteriorEquivCAM b k (b.exteriorPower k I))
        (exteriorEquivCAM b l (b.exteriorPower l J)))) : ExteriorAlgebra ℝ E) = _
    change _ = (b.exteriorPower k I : ExteriorAlgebra ℝ E) *
      (b.exteriorPower l J : ExteriorAlgebra ℝ E)
    have hb (q : ℕ) (I : Index n q) :
        b.exteriorPower q I = exteriorPower.ιMulti ℝ q (basisTuple b I) := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      rfl
    rw [hb k, hb l]
    have hh : wedgeCAM b (exteriorEquivCAM b k (exteriorPower.ιMulti ℝ k (basisTuple b I)))
        (exteriorEquivCAM b l (exteriorPower.ιMulti ℝ l (basisTuple b J))) =
      exteriorEquivCAM b (k+l) (exteriorPower.ιMulti ℝ (k+l)
        (Fin.append (basisTuple b I) (basisTuple b J))) := by
      ext v
      exact wedge_ιMulti_eval b _ _ v
    rw [hh, LinearEquiv.symm_apply_apply, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]
  exact DFunLike.congr_fun (DFunLike.congr_fun hlr X) Y

#print axioms exteriorEquivCAM_wedge_mul

private theorem pairing_coeff_sum (c : Basis (Fin n) ℝ E)
    (X Y : Wedge k E) :
    exteriorPairing c.toDual k X Y =
      ∑ i : Index n k, (exteriorEquivCAM c k X) (basisTuple c i) *
        (exteriorEquivCAM c k Y) (basisTuple c i) := by
  conv_lhs => rw [← (c.exteriorPower k).sum_repr Y]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (c.exteriorPower k |>.repr Y i)]
  congr 1
  · have hb : (c.exteriorPower k) i = exteriorPower.ιMulti ℝ k (basisTuple c i) := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      rfl
    rw [hb, ← exteriorEquivCAM_apply_pairing c c.toDual c.coe_toDual_self]
  · have h := congrArg (fun Z : Wedge k E => exteriorEquivCAM c k Z (basisTuple c i))
      ((c.exteriorPower k).sum_repr Y)
    simp only [map_sum, map_smul, exteriorEquivCAM_basis, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, basisCovector_basisTuple, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    exact h

private theorem flat_pairing_eq (c : Basis (Fin n) ℝ E) (h : k+l=n)
    (A B : AlternatingFiber E k) :
    h ▸ wedgeCAM c A (starCAM c h B) =
      (∑ i : Index n k, A (basisTuple c i) * B (basisTuple c i)) •
        exteriorEquivCAM c n (volumeWedge c) := by
  subst n
  let X := (exteriorEquivCAM c k).symm A
  let Y := (exteriorEquivCAM c k).symm B
  have hh : starCAM c rfl B = exteriorEquivCAM c l (hodgeStarBetween c rfl Y) := rfl
  have hA : A = exteriorEquivCAM c k X := (LinearEquiv.apply_symm_apply _ _).symm
  rw [hh, hA]
  apply (exteriorEquivCAM c (k+l)).symm.injective
  apply Subtype.val_injective
  rw [exteriorEquivCAM_wedge_mul, map_smul, LinearEquiv.symm_apply_apply,
    wedge_hodgeStar_eq_pairing_volume c rfl c.toDual c.coe_toDual_self, pairing_coeff_sum]
  simp [Y]

#print axioms flat_pairing_eq

private theorem volumeCAM_eval (c : Basis (Fin n) ℝ E) (v : Fin n → E) :
    exteriorEquivCAM c n (volumeWedge c) v = c.det v := by
  rw [volumeWedge_eq_ιMulti, exteriorEquivCAM_apply_pairing c c.toDual c.coe_toDual_self,
    exteriorPairing_decomposable, Basis.det_apply, ← Matrix.det_transpose (c.toMatrix v)]
  congr 1
  ext i j
  simp [Matrix.transpose_apply, Basis.toMatrix_apply, Basis.toDual_apply_right]

section Manifold

open Ch17ManifoldHodgeLaplacian Ch15ChartNaturality
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem inChart_regrade_apply {j q : ℕ} (h : j=q) (A : Form E M j)
    (p : M) (y : E) (v : Fin q → E) :
    Form.inChart (regradeForm h A) p y v = (h ▸ Form.inChart A p y : AlternatingFiber E q) v := by
  subst q
  rfl

/-- Exact coefficient of the native Hodge pairing in an arbitrary ordered chart:
a positive volume density multiplies the Euclidean coefficient dot product
in any positively oriented orthonormal frame for the metric at the point. -/
theorem topFormCoefficient_hodgePairing_eq (b c : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (h : k+l=n) (g : RiemannianMetric E M) (A B : Form E M k)
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target)
    (hc : (metricInChart g p y).bilinear = c.toDual) (hor : c.orientation = b.orientation) :
    topFormCoefficient b (formWedgeTo b h A (manifoldHodgeStar b h g B)) p y =
      c.det b * ∑ i : Index n k, Form.inChart A p y (basisTuple c i) *
        Form.inChart B p y (basisTuple c i) := by
  rw [topFormCoefficient, formWedgeTo, inChart_regrade_apply, formWedge_inChart,
    manifoldHodgeStar_inChart b ho h g B p hy, starInChart,
    coordinateHodgeStar_eq_of_orthonormal_reference b c h _ hc hor, wedgeCAM_independent b c,
    flat_pairing_eq, ContinuousAlternatingMap.smul_apply, volumeCAM_eval, smul_eq_mul, mul_comm]

/-- The pairing density is symmetric, before integration. -/
theorem formHodgePairing_symmetric (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (h : k+l=n) (g : RiemannianMetric E M) (A B : Form E M k) :
    formWedgeTo b h A (manifoldHodgeStar b h g B) =
      formWedgeTo b h B (manifoldHodgeStar b h g A) := by
  apply form_eq_of_inChart
  intro p y hy
  apply topCovector_ext b
  change topFormCoefficient b (formWedgeTo b h A (manifoldHodgeStar b h g B)) p y =
    topFormCoefficient b (formWedgeTo b h B (manifoldHodgeStar b h g A)) p y
  obtain ⟨c, hc, hor⟩ := metric_exists_oriented_orthonormal_basis b (metricInChart g p y)
  rw [topFormCoefficient_hodgePairing_eq b c ho h g A B p hy hc hor,
    topFormCoefficient_hodgePairing_eq b c ho h g B A p hy hc hor]
  simp_rw [mul_comm (Form.inChart A p y _)]

/-- The actual density of a form paired with itself is nonnegative in every
positive chart and strictly positive exactly where that chart covector is nonzero. -/
theorem topFormCoefficient_hodgePairing_self (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (h : k+l=n) (g : RiemannianMetric E M) (A : Form E M k)
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target) :
    0 ≤ topFormCoefficient b (formWedgeTo b h A (manifoldHodgeStar b h g A)) p y ∧
      (0 < topFormCoefficient b (formWedgeTo b h A (manifoldHodgeStar b h g A)) p y ↔
        Form.inChart A p y ≠ 0) := by
  classical
  obtain ⟨c, hc, hor⟩ := metric_exists_oriented_orthonormal_basis b (metricInChart g p y)
  have hcpos : 0 < c.det b := (c.orientation_eq_iff_det_pos b).mp hor
  rw [topFormCoefficient_hodgePairing_eq b c ho h g A A p hy hc hor]
  have hnn (i : Index n k) : 0 ≤ Form.inChart A p y (basisTuple c i) *
      Form.inChart A p y (basisTuple c i) := mul_self_nonneg _
  refine ⟨mul_nonneg hcpos.le (Finset.sum_nonneg (fun i _ => hnn i)), ⟨?_, ?_⟩⟩
  · intro hp hz
    simp [hz] at hp
  · intro hA
    obtain ⟨i, hi⟩ : ∃ i : Index n k, Form.inChart A p y (basisTuple c i) ≠ 0 := by
      by_contra! hall
      apply hA
      have hs := sum_basisCovector_eval c (Form.inChart A p y)
      simpa [hall] using hs.symm
    exact mul_pos hcpos (Finset.sum_pos' (fun i _ => hnn i)
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)

#print axioms topFormCoefficient_hodgePairing_eq
#print axioms formHodgePairing_symmetric
#print axioms topFormCoefficient_hodgePairing_self

omit [FiniteDimensional ℝ E] in
private theorem inChart_ne_zero_at {p x : M} (A : Form E M k)
    (hx : x ∈ (chartAt E p).source) (hA : A x ≠ 0) :
    Form.inChart A p (chartAt E p x) ≠ 0 := by
  intro hz
  apply hA
  ext v
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) x
  let Di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm (chartAt E p x)
  have hw := DFunLike.congr_fun hz (fun i => D (v i))
  change A ((chartAt E p).symm (chartAt E p x)) (fun i => Di (D (v i))) = 0 at hw
  rw [(chartAt E p).left_inv hx] at hw
  have he : (fun i => Di (D (v i))) = (show Fin k → E from v) := by
    funext i
    exact DFunLike.congr_fun (chartInverse_forwardDeriv p x hx) (v i)
  rwa [he] at hw

open Ch17TopIntegralPositivity
variable [T2Space M] [CompactSpace M] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- The literal compact integrated pairing from the textbook. -/
def compactHodgePairing (b : Basis (Fin n) ℝ E) (h : k+l=n) (g : RiemannianMetric E M)
    (A B : Form E M k) : ℝ :=
  compactTopIntegral μ b (formWedgeTo b h A (manifoldHodgeStar b h g B))

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The compact integrated Hodge pairing is symmetric. -/
theorem compactHodgePairing_symm (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (h : k+l=n) (g : RiemannianMetric E M) (A B : Form E M k) :
    compactHodgePairing μ b h g A B = compactHodgePairing μ b h g B A := by
  unfold compactHodgePairing
  rw [formHodgePairing_symmetric b ho h g A B]

/-- The compact integrated Hodge pairing is nonnegative on a smooth form. -/
theorem compactHodgePairing_self_nonneg (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (h : k+l=n) (g : RiemannianMetric E M) (hg : MetricCoefficientsSmooth b g)
    (A : Form E M k) (hA : A.IsSmooth) : 0 ≤ compactHodgePairing μ b h g A A := by
  apply compactTopIntegral_nonneg_of_coeff μ b ho _
    (formWedgeTo_isSmooth b h _ _ hA (manifoldHodgeStar_isSmooth b ho h g hg A hA))
  intro p y hy
  exact (topFormCoefficient_hodgePairing_self b ho h g A p hy).1

/-- The compact integrated Hodge pairing is strictly positive on any nonzero
smooth form. A positive local value is promoted to positive Haar integral
using genuine nonnegative chart cutoffs. -/
theorem compactHodgePairing_self_pos (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (h : k+l=n) (g : RiemannianMetric E M) (hg : MetricCoefficientsSmooth b g)
    (A : Form E M k) (hA : A.IsSmooth) (h0 : A ≠ 0) :
    0 < compactHodgePairing μ b h g A A := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, A x ≠ 0 := by
    by_contra! hz
    apply h0
    funext x
    exact hz x
  refine compactTopIntegral_pos_of_coeff μ b ho _
    (formWedgeTo_isSmooth b h _ _ hA (manifoldHodgeStar_isSmooth b ho h g hg A hA)) ?_ x ?_
  · intro p y hy
    exact (topFormCoefficient_hodgePairing_self b ho h g A p hy).1
  · intro p hp
    have hy := (chartAt E p).map_source hp
    exact (topFormCoefficient_hodgePairing_self b ho h g A p hy).2.mpr
      (inChart_ne_zero_at A hp hx)

#print axioms compactHodgePairing_symm
#print axioms compactHodgePairing_self_nonneg
#print axioms compactHodgePairing_self_pos

end Manifold
end CannasHarness.Smooth.Ch17HodgePositivity
