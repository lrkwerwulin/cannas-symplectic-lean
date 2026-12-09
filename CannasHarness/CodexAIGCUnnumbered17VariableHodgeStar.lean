import CannasHarness.CodexAIGCUnnumbered17HodgeCovector
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Cannas da Silva §17.1, PDF106:b007 (printed 98), analytic prerequisite
for the variable-metric use of star in δ and the pairing before PDF107:b001.
The local formula is on the actual continuous real alternating forms. -/

set_option autoImplicit false
noncomputable section

open Set Module
open scoped BigOperators ContDiff Manifold Matrix

namespace CannasHarness.Smooth.Ch17VariableHodgeStar

open Ch17HodgeStar Ch17HodgeCovector
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {n k l : ℕ}

abbrev MetricMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The coefficient of the oriented metric volume in a fixed positive
coordinate frame. -/
def gramDensity (G : MetricMatrix n) : ℝ := Real.sqrt G.det

/-- Matrix coefficient of the exterior power of inverse Gram raising:
rows are in the increasing output set I, columns in the increasing
input set J. The harmless displayed transpose matches ιMultiDual. -/
def inverseGramMinor (G : MetricMatrix n) (I J : Index n k) : ℝ :=
  (Matrix.of fun i j : Fin k =>
    G⁻¹ (Set.powersetCard.ofFinEmbEquiv.symm I j) (Set.powersetCard.ofFinEmbEquiv.symm J i)).det

/-- Actual native CAM coordinate formula. It does not choose a varying
orthonormal frame. -/
def coordinateHodgeStar (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (G : MetricMatrix n) (A : AlternatingFiber E k) : AlternatingFiber E l :=
  gramDensity G • ∑ I : Index n k,
    (∑ J : Index n k, inverseGramMinor G I J * A (basisTuple b J)) •
      (shuffleSign h I • basisCovector b (complement h I))

omit [FiniteDimensional ℝ E] in
private theorem toLin_repr (b : Basis (Fin n) ℝ E) (G : MetricMatrix n) (i j : Fin n) :
    b.repr (Matrix.toLin b b G (b j)) i = G i j := by
  rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]

omit [FiniteDimensional ℝ E] in
theorem inverseGramMinor_eq_raise_basis (b : Basis (Fin n) ℝ E) (G : MetricMatrix n)
    (I J : Index n k) :
    (b.exteriorPower k).repr
      (exteriorPower.map k (Matrix.toLin b b G⁻¹) (b.exteriorPower k J)) I =
      inverseGramMinor G I J := by
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.map_apply_ιMulti, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, Function.comp_apply, Basis.coord_apply,
    toLin_repr, inverseGramMinor]

private theorem encode_eq_coords (b : Basis (Fin n) ℝ E) (A : AlternatingFiber E k) :
    (exteriorEquivCAM b k).symm A =
      ∑ J : Index n k, A (basisTuple b J) • b.exteriorPower k J := rfl

private theorem repr_raised (b : Basis (Fin n) ℝ E) (G : MetricMatrix n)
    (A : AlternatingFiber E k) (I : Index n k) :
    (b.exteriorPower k).repr
      (exteriorPower.map k (Matrix.toLin b b G⁻¹) ((exteriorEquivCAM b k).symm A)) I =
      ∑ J : Index n k, inverseGramMinor G I J * A (basisTuple b J) := by
  rw [encode_eq_coords,map_sum,map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro J _
  rw [map_smul,map_smul,Finsupp.smul_apply,smul_eq_mul,inverseGramMinor_eq_raise_basis,mul_comm]

/-- The inverse-Gram minor formula is exactly exterior raising of all k
slots, then the true Euclidean signed complementary star, then the volume
scale. This identifies it on the actual continuous covector carrier. -/
theorem coordinateHodgeStar_eq_transported (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (G : MetricMatrix n) (A : AlternatingFiber E k) :
    coordinateHodgeStar b h G A =
      gramDensity G • exteriorEquivCAM b l
        (hodgeStarBetween b h
          (exteriorPower.map k (Matrix.toLin b b G⁻¹) ((exteriorEquivCAM b k).symm A))) := by
  let X := exteriorPower.map k (Matrix.toLin b b G⁻¹) ((exteriorEquivCAM b k).symm A)
  have hX : X = ∑ I : Index n k,
      (∑ J : Index n k, inverseGramMinor G I J * A (basisTuple b J)) • b.exteriorPower k I := by
    conv_lhs => rw [← (b.exteriorPower k).sum_repr X]
    exact Finset.sum_congr rfl (fun I _ => by rw [repr_raised b G A I])
  unfold coordinateHodgeStar
  change _ = gramDensity G • exteriorEquivCAM b l (hodgeStarBetween b h X)
  rw [hX,map_sum,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro I _
  rw [map_smul,hodgeStarBetween_basis,map_smul,map_smul,exteriorEquivCAM_basis]

/-- The exact wedge identity on the underlying genuine graded exterior
carrier and continuous covectors. Pairing is given by the inverse Gram
on every raised slot, and volume has coefficient √det G. -/
theorem coordinateHodgeStar_wedge (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (G : MetricMatrix n) (A B : AlternatingFiber E k) :
    ((exteriorEquivCAM b k).symm A : ExteriorAlgebra ℝ E) *
      ((exteriorEquivCAM b l).symm (coordinateHodgeStar b h G B) : ExteriorAlgebra ℝ E) =
      exteriorPairing b.toDual k ((exteriorEquivCAM b k).symm A)
        (exteriorPower.map k (Matrix.toLin b b G⁻¹) ((exteriorEquivCAM b k).symm B)) •
          (gramDensity G • (volumeWedge b : ExteriorAlgebra ℝ E)) := by
  rw [coordinateHodgeStar_eq_transported,map_smul,LinearEquiv.symm_apply_apply]
  change _ * (gramDensity G • _) = _
  rw [Algebra.mul_smul_comm, wedge_hodgeStar_eq_pairing_volume b h b.toDual b.coe_toDual_self,
    smul_smul,smul_smul,mul_comm]

/-- Calibration at an orthonormal positive frame: the Gram matrix is
the identity and the new operator is exactly the V58 metric star. -/
theorem coordinateHodgeStar_identity (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (A : AlternatingFiber E k) :
    coordinateHodgeStar b h (1 : MetricMatrix n) A = starCAM b h A := by
  rw [coordinateHodgeStar_eq_transported]
  simp only [gramDensity, Matrix.det_one, Real.sqrt_one, one_smul, inv_one]
  have hId : Matrix.toLin b b (1 : MetricMatrix n) = LinearMap.id := by simp
  rw [hId,exteriorPower.map_id]
  rfl

section Smooth
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem det_smooth_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : P → Matrix ι ι ℝ) (U : Set P)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ContDiffOn ℝ ∞ (fun x => (G x).det) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  exact contDiffOn_const.mul (contDiffOn_prod (fun j _ => hG (σ j) j))

/-- Actual matrix inverse entries are smooth on nonsingular chart regions.
Cramer's determinant expression is used, with no spectral frame choice. -/
theorem inverseGram_smooth_entries (G : P → MetricMatrix n) (U : Set P)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hPos : ∀ x ∈ U, 0 < (G x).det) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ i j) U := by
  have hdet := det_smooth_entries G U hG
  have hinv := hdet.inv (fun x hx => (hPos x hx).ne')
  have hadj : ContDiffOn ℝ ∞ (fun x => (G x).adjugate i j) U := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth_entries
    intro a b
    by_cases ha : a = j
    · subst a
      change ContDiffOn ℝ ∞ (fun x : P => (G x).updateRow j (Pi.single i (1 : ℝ)) j b) U
      simp only [Matrix.updateRow_self]
      let c : ℝ := (Pi.single i (1 : ℝ) : Fin n → ℝ) b
      change ContDiffOn ℝ ∞ (fun _ : P => c) U
      exact contDiffOn_const
    · simpa only [Matrix.updateRow_ne ha] using hG a b
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using hinv.mul hadj

theorem gramDensity_smooth (G : P → MetricMatrix n) (U : Set P)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hPos : ∀ x ∈ U, 0 < (G x).det) :
    ContDiffOn ℝ ∞ (fun x => gramDensity (G x)) U :=
  (det_smooth_entries G U hG).sqrt (fun x hx => (hPos x hx).ne')

theorem inverseGramMinor_smooth (G : P → MetricMatrix n) (U : Set P)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hPos : ∀ x ∈ U, 0 < (G x).det) (I J : Index n k) :
    ContDiffOn ℝ ∞ (fun x => inverseGramMinor (G x) I J) U := by
  unfold inverseGramMinor
  apply det_smooth_entries
  intro i j
  exact inverseGram_smooth_entries G U hG hPos _ _

private def evalReal (v : Fin k → E) : AlternatingFiber E k →L[ℝ] ℝ :=
  (show AlternatingFiber E k →ₗ[ℝ] ℝ from {
    toFun := fun A => A v
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }).mkContinuous (∏ i, ‖v i‖)
      (fun A => (A.le_opNorm v).trans_eq (mul_comm _ _))

/-- Actual variable-metric Hodge star has smoothly varying continuous
alternating forms in fixed coordinates. The hypotheses are precisely
smooth Gram entries on the chart and positive determinant. -/
theorem coordinateHodgeStar_smooth (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (G : P → MetricMatrix n) (A : P → AlternatingFiber E k) (U : Set P)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hPos : ∀ x ∈ U, 0 < (G x).det) (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun x => coordinateHodgeStar b h (G x) (A x)) U := by
  unfold coordinateHodgeStar
  apply (gramDensity_smooth G U hG hPos).smul
  apply ContDiffOn.sum
  intro I _
  have hs : ContDiffOn ℝ ∞ (fun x => ∑ J : Index n k,
      inverseGramMinor (G x) I J * A x (basisTuple b J)) U :=
    ContDiffOn.sum (fun J _ => (inverseGramMinor_smooth G U hG hPos I J).mul
      ((evalReal (basisTuple b J)).contDiff.comp_contDiffOn hA))
  exact hs.smul (show ContDiffOn ℝ ∞
      (fun _ : P => shuffleSign h I • basisCovector b (complement h I)) U from contDiffOn_const)

end Smooth

#print axioms inverseGramMinor_eq_raise_basis
#print axioms coordinateHodgeStar_eq_transported
#print axioms coordinateHodgeStar_wedge
#print axioms coordinateHodgeStar_identity
#print axioms inverseGram_smooth_entries
#print axioms coordinateHodgeStar_smooth


/-- A positive real quadratic form forces the real Gram determinant to be
positive. The proof uses the nonsingular convex segment from the identity,
not a choice of eigenvectors or a smooth orthonormal frame. -/
theorem det_pos_of_quadratic_pos (G : MetricMatrix n)
    (hG : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (G *ᵥ v)) : 0 < G.det := by
  let T (t : ℝ) : MetricMatrix n := (1-t) • (1 : MetricMatrix n) + t • G
  have h0 : T 0 = 1 := by simp [T]
  have h1 : T 1 = G := by simp [T]
  have hEntries (i j : Fin n) : ContDiffOn ℝ ∞ (fun t => T t i j) (Icc (0 : ℝ) 1) := by
    let d : ℝ := (1 : MetricMatrix n) i j
    let g : ℝ := G i j
    change ContDiffOn ℝ ∞ (fun t : ℝ => (1-t) * d + t * g) _
    have hi : ContDiffOn ℝ ∞ (fun t : ℝ => t) (Icc (0 : ℝ) 1) := contDiffOn_id
    have h₁ : ContDiffOn ℝ ∞ (fun _ : ℝ => (1 : ℝ)) (Icc (0 : ℝ) 1) := contDiffOn_const
    have hd : ContDiffOn ℝ ∞ (fun _ : ℝ => d) (Icc (0 : ℝ) 1) := contDiffOn_const
    have hg : ContDiffOn ℝ ∞ (fun _ : ℝ => g) (Icc (0 : ℝ) 1) := contDiffOn_const
    exact ((h₁.sub hi).mul hd).add (hi.mul hg)
  have hd : ContinuousOn (fun t => (T t).det) (Icc (0 : ℝ) 1) :=
    (det_smooth_entries T _ hEntries).continuousOn
  have hquad (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (v : Fin n → ℝ) (hv : v ≠ 0) :
      0 < v ⬝ᵥ (T t *ᵥ v) := by
    have hv' : 0 < v ⬝ᵥ v := by
      have hi : ∃ i, v i ≠ 0 := by
        by_contra! h
        exact hv (funext h)
      obtain ⟨i,hi⟩ := hi
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
        ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩
    unfold T
    rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
      dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    rcases ht.2.eq_or_lt with heq|hlt
    · simp [heq,hG v hv]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) hv')
        (mul_nonneg ht.1 (hG v hv).le)
  have hdet (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (T t).det ≠ 0 := by
    apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det (A := T t)).mp
    apply (Matrix.mulVec_injective_iff_isUnit (A := T t)).mp
    intro v w h
    by_contra hn
    have hpos := hquad t ht (v-w) (sub_ne_zero.mpr hn)
    rw [Matrix.mulVec_sub,h,sub_self,dotProduct_zero] at hpos
    exact (lt_irrefl 0) hpos
  by_contra hn
  have hz : (0 : ℝ) ∈ Icc (T 1).det (T 0).det := by
    rw [h0,h1,Matrix.det_one]
    exact ⟨le_of_not_gt hn,by norm_num⟩
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hd hz
  exact hdet t ht htz

/-- Actual Gram entries of the harness's positive inner product in the
fixed coordinate basis. -/
def gramOfMetric (b : Basis (Fin n) ℝ E) (g : PositiveInnerProduct E) : MetricMatrix n :=
  fun i j => g.bilinear (b i) (b j)

omit [FiniteDimensional ℝ E] in
theorem gramOfMetric_quadratic (b : Basis (Fin n) ℝ E) (g : PositiveInnerProduct E) (v : Fin n → ℝ) :
    v ⬝ᵥ (gramOfMetric b g *ᵥ v) = g.bilinear (b.equivFun.symm v) (b.equivFun.symm v) := by
  let x : E := ∑ i, v i • b i
  have hx : b.equivFun.symm v = x := b.equivFun_symm_apply v
  rw [hx]
  symm
  calc
    g.bilinear x x = ∑ i, v i * g.bilinear (b i) x := by
      have hh := congrArg (fun L : E →ₗ[ℝ] ℝ => L x)
        (map_sum g.bilinear (fun i : Fin n => v i • b i) Finset.univ)
      simpa only [x,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using hh
    _ = _ := by
      unfold dotProduct Matrix.mulVec
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      change g.bilinear (b i) (∑ j, v j • b j) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,smul_eq_mul,mul_comm]
      rfl

omit [FiniteDimensional ℝ E] in
theorem gramOfMetric_det_pos (b : Basis (Fin n) ℝ E) (g : PositiveInnerProduct E) :
    0 < (gramOfMetric b g).det := by
  apply det_pos_of_quadratic_pos
  intro v hv
  rw [gramOfMetric_quadratic]
  apply g.positive
  intro h
  exact hv (b.equivFun.symm.injective (h.trans (map_zero _).symm))

/-- For actual smooth metric coefficients of positive inner products, the
coordinate star is smooth without a separate determinant assumption. -/
theorem coordinateHodgeStar_smooth_of_metric {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (g : P → PositiveInnerProduct E) (A : P → AlternatingFiber E k) (U : Set P)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => (g x).bilinear (b i) (b j)) U)
    (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun x => coordinateHodgeStar b h (gramOfMetric b (g x)) (A x)) U :=
  coordinateHodgeStar_smooth b h _ A U hg (fun x _ => gramOfMetric_det_pos b (g x)) hA

#print axioms det_pos_of_quadratic_pos
#print axioms gramOfMetric_det_pos
#print axioms coordinateHodgeStar_smooth_of_metric


section IntrinsicComparison

private def relativeMetricMap (b c : Basis (Fin n) ℝ E) : E ≃ₗ[ℝ] E :=
  c.toDualEquiv.trans b.toDualEquiv.symm

omit [FiniteDimensional ℝ E] in
private theorem relativeMetricMap_toDual (b c : Basis (Fin n) ℝ E) :
    b.toDual.comp (relativeMetricMap b c).toLinearMap = c.toDual := by
  apply LinearMap.ext
  intro x
  change b.toDualEquiv (b.toDualEquiv.symm (c.toDualEquiv x)) = c.toDualEquiv x
  exact b.toDualEquiv.apply_symm_apply _

omit [FiniteDimensional ℝ E] in
private theorem relativeMetricMap_repr (b c : Basis (Fin n) ℝ E) (x : E) (i : Fin n) :
    b.repr (relativeMetricMap b c x) i = c.toDual x (b i) := by
  rw [← b.toDual_apply_left]
  exact DFunLike.congr_fun (DFunLike.congr_fun (relativeMetricMap_toDual b c) x) (b i)

omit [FiniteDimensional ℝ E] in
private theorem relativeMetricMap_gram (b c : Basis (Fin n) ℝ E) (g : PositiveInnerProduct E)
    (hg : g.bilinear = c.toDual) :
    (relativeMetricMap b c).toLinearMap = Matrix.toLin b b (gramOfMetric b g) := by
  apply (LinearMap.toMatrix b b).injective
  ext i j
  rw [LinearMap.toMatrix_toLin,LinearMap.toMatrix_apply]
  change b.repr (relativeMetricMap b c (b j)) i = g.bilinear (b i) (b j)
  rw [relativeMetricMap_repr, ← hg, g.symmetric]

omit [FiniteDimensional ℝ E] in
private theorem inverseGram_cancel_relative (b c : Basis (Fin n) ℝ E) (g : PositiveInnerProduct E)
    (hg : g.bilinear = c.toDual) (X : Wedge k E) :
    exteriorPower.map k (Matrix.toLin b b (gramOfMetric b g)⁻¹)
      (exteriorPower.map k (relativeMetricMap b c).toLinearMap X) = X := by
  have hInv : IsUnit (gramOfMetric b g).det := isUnit_iff_ne_zero.mpr (gramOfMetric_det_pos b g).ne'
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp,relativeMetricMap_gram b c g hg,
    ← Matrix.toLin_mul b b b, Matrix.nonsing_inv_mul _ hInv]
  have hId : Matrix.toLin b b (1 : MetricMatrix n) = LinearMap.id := by simp
  rw [hId,exteriorPower.map_id]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem exteriorPairing_relative (b c : Basis (Fin n) ℝ E) (X Y : Wedge k E) :
    exteriorPairing b.toDual k (exteriorPower.map k (relativeMetricMap b c).toLinearMap X) Y =
      exteriorPairing c.toDual k X Y := by
  unfold exteriorPairing
  have he :
      exteriorPower.map k b.toDual (exteriorPower.map k (relativeMetricMap b c).toLinearMap X) =
        exteriorPower.map k c.toDual X := by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp,relativeMetricMap_toDual]
  simp only [LinearMap.comp_apply,he]

private theorem decode_relative (b c : Basis (Fin n) ℝ E) (X : Wedge k E) :
    exteriorEquivCAM b k (exteriorPower.map k (relativeMetricMap b c).toLinearMap X) =
      exteriorEquivCAM c k X := by
  ext v
  rw [exteriorEquivCAM_apply_pairing b b.toDual b.coe_toDual_self,
    exteriorEquivCAM_apply_pairing c c.toDual c.coe_toDual_self, exteriorPairing_relative]

private theorem encode_relative (b c : Basis (Fin n) ℝ E) (A : AlternatingFiber E k) :
    (exteriorEquivCAM b k).symm A =
      exteriorPower.map k (relativeMetricMap b c).toLinearMap ((exteriorEquivCAM c k).symm A) := by
  apply (exteriorEquivCAM b k).injective
  rw [LinearEquiv.apply_symm_apply, decode_relative,LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
private theorem exteriorPower_map_coe (b : Basis (Fin n) ℝ E) (L : E →ₗ[ℝ] E)
    (X : Wedge k E) :
    (exteriorPower.map k L X : ExteriorAlgebra ℝ E) =
      ExteriorAlgebra.map L (X : ExteriorAlgebra ℝ E) := by
  let f : Wedge k E →ₗ[ℝ] ExteriorAlgebra ℝ E :=
    (⋀[ℝ]^k E).subtype.comp (exteriorPower.map k L)
  let g : Wedge k E →ₗ[ℝ] ExteriorAlgebra ℝ E :=
    (ExteriorAlgebra.map L).toLinearMap.comp (⋀[ℝ]^k E).subtype
  have h : f = g := by
    apply (b.exteriorPower k).ext
    intro s
    change (exteriorPower.map k L (b.exteriorPower k s) : ExteriorAlgebra ℝ E) =
      ExteriorAlgebra.map L (b.exteriorPower k s : ExteriorAlgebra ℝ E)
    simp only [exteriorPower.basis_apply,exteriorPower.ιMulti_family,
      exteriorPower.map_apply_ιMulti,exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.map_apply_ιMulti]
  exact DFunLike.congr_fun h X

omit [FiniteDimensional ℝ E] in
private theorem toDual_pairing_coords (c : Basis (Fin n) ℝ E) (u v : E) :
    c.toDual u v = ∑ i : Fin n, c.repr u i * c.repr v i := by
  have h := congrArg (c.toDual u) (c.sum_repr v)
  rw [map_sum] at h
  symm at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,c.toDual_apply_left,mul_comm]

omit [FiniteDimensional ℝ E] in
private theorem gramOfMetric_transpose_mul (b c : Basis (Fin n) ℝ E) (g : PositiveInnerProduct E)
    (hg : g.bilinear = c.toDual) :
    gramOfMetric b g = (c.toMatrix b)ᵀ * c.toMatrix b := by
  ext i j
  change g.bilinear (b i) (b j) = _
  rw [hg,toDual_pairing_coords,Matrix.mul_apply]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem relativeMetricMap_volume (b c : Basis (Fin n) ℝ E) (g : PositiveInnerProduct E)
    (hg : g.bilinear = c.toDual) (ho : c.orientation = b.orientation) :
    ExteriorAlgebra.map (relativeMetricMap b c).toLinearMap (volumeWedge c : ExteriorAlgebra ℝ E) =
      gramDensity (gramOfMetric b g) • (volumeWedge b : ExteriorAlgebra ℝ E) := by
  have hPos : 0 < c.det b := (c.orientation_eq_iff_det_pos b).mp ho
  have hDen : gramDensity (gramOfMetric b g) = c.det b := by
    rw [gramDensity,gramOfMetric_transpose_mul b c g hg,Matrix.det_mul,Matrix.det_transpose,
      ← Basis.det_apply, ← sq, Real.sqrt_sq hPos.le]
  let c' := c.map (relativeMetricMap b c)
  have hMap : ExteriorAlgebra.map (relativeMetricMap b c).toLinearMap
      (volumeWedge c : ExteriorAlgebra ℝ E) = (volumeWedge c' : ExteriorAlgebra ℝ E) := by
    rw [volumeWedge_eq_ιMulti,volumeWedge_eq_ιMulti,exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe,ExteriorAlgebra.map_apply_ιMulti]
    rfl
  have hDet : b.det c' = c.det b := by
    rw [Basis.det_apply,Basis.det_apply, ← Matrix.det_transpose (c.toMatrix b)]
    congr 1
    ext i j
    change b.repr (relativeMetricMap b c (c j)) i = c.repr (b i) j
    rw [relativeMetricMap_repr,c.toDual_apply_right]
  rw [hMap,volumeWedge_changeBasis b c',hDet,hDen]
  rfl

/-- The variable-chart formula really is the pointwise V58 metric star: in
any single orthonormal frame of the positive metric having the same
orientation, both actual continuous forms agree. The comparison is
pointwise; the smoothness proof above does not pick a field of frames. -/
theorem coordinateHodgeStar_eq_of_orthonormal_reference (b c : Basis (Fin n) ℝ E)
    (h : k+l=n) (g : PositiveInnerProduct E) (hg : g.bilinear = c.toDual)
    (ho : c.orientation = b.orientation) (A : AlternatingFiber E k) :
    coordinateHodgeStar b h (gramOfMetric b g) A = starCAM c h A := by
  apply (exteriorEquivCAM b l).symm.injective
  apply wedge_right_separates b h
  intro X
  obtain ⟨B,rfl⟩ := (exteriorEquivCAM b k).symm.surjective X
  rw [coordinateHodgeStar_wedge,
    encode_relative b c B,encode_relative b c A,inverseGram_cancel_relative b c g hg,
    exteriorPairing_relative,encode_relative b c (starCAM c h A)]
  rw [exteriorPower_map_coe b,exteriorPower_map_coe b, ← map_mul]
  have hStar : (exteriorEquivCAM c l).symm (starCAM c h A) =
      hodgeStarBetween c h ((exteriorEquivCAM c k).symm A) := by
    rw [show A = exteriorEquivCAM c k ((exteriorEquivCAM c k).symm A) from
      (LinearEquiv.apply_symm_apply _ _).symm] at ⊢
    rw [starCAM_exterior,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rw [hStar,wedge_hodgeStar_eq_pairing_volume c h c.toDual c.coe_toDual_self,map_smul,
    relativeMetricMap_volume b c g hg ho]

end IntrinsicComparison

#print axioms coordinateHodgeStar_eq_of_orthonormal_reference


omit [FiniteDimensional ℝ E] in
/-- The pointwise comparison hypothesis is precisely the usual Gram-δ
condition of an orthonormal frame. -/
theorem metric_eq_toDual_iff_orthonormal (b : Basis (Fin n) ℝ E) (g : PositiveInnerProduct E) :
    g.bilinear = b.toDual ↔ ∀ i j, g.bilinear (b i) (b j) = if i = j then 1 else 0 := by
  constructor
  · intro h i j
    rw [h,b.toDual_apply]
  · intro h
    apply b.ext
    intro i
    apply b.ext
    intro j
    rw [b.toDual_apply]
    exact h i j

/-- Fixed positive coordinate frames give the same pointwise operator when
compared to an orthonormal frame of the metric at that point. -/
theorem coordinateHodgeStar_eq_of_oriented_frames (b c d : Basis (Fin n) ℝ E) (h : k+l=n)
    (g : PositiveInnerProduct E) (hg : g.bilinear = d.toDual)
    (hb : d.orientation = b.orientation) (hc : d.orientation = c.orientation)
    (A : AlternatingFiber E k) :
    coordinateHodgeStar b h (gramOfMetric b g) A =
      coordinateHodgeStar c h (gramOfMetric c g) A := by
  rw [coordinateHodgeStar_eq_of_orthonormal_reference b d h g hg hb,
    coordinateHodgeStar_eq_of_orthonormal_reference c d h g hg hc]

/-- The actual variable-metric coordinate codifferential on an open
coordinate region. Input degree is k+1; the returned continuous real
alternating form has degree k. The exterior derivative is Mathlib's
derivative of the literal starred field, with its varying coefficients. -/
def metricCodifferentialWithin (b : Basis (Fin n) ℝ E) (hk : k+1≤n)
    (g : E → PositiveInnerProduct E) (U : Set E)
    (A : E → AlternatingFiber E (k+1)) (x : E) : AlternatingFiber E k :=
  ((-1 : ℝ)^(n*(k+2)+1)) •
    coordinateHodgeStar b (show ((n-(k+1))+1)+k=n by omega) (gramOfMetric b (g x))
      (extDerivWithin (fun y => coordinateHodgeStar b
        (show (k+1)+(n-(k+1))=n by omega) (gramOfMetric b (g y)) (A y)) U x)

theorem metricCodifferentialWithin_smooth (b : Basis (Fin n) ℝ E) (hk : k+1≤n)
    (g : E → PositiveInnerProduct E) (U : Set E) (hU : IsOpen U)
    (A : E → AlternatingFiber E (k+1))
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => (g x).bilinear (b i) (b j)) U)
    (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (metricCodifferentialWithin b hk g U A) U := by
  let Astar : E → AlternatingFiber E (n-(k+1)) :=
    fun x => coordinateHodgeStar b (show (k+1)+(n-(k+1))=n by omega) (gramOfMetric b (g x)) (A x)
  have hs : ContDiffOn ℝ ∞ Astar U := coordinateHodgeStar_smooth_of_metric b _ g A U hg hA
  let D : (E →L[ℝ] AlternatingFiber E (n-(k+1))) →L[ℝ] AlternatingFiber E ((n-(k+1))+1) :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ
  have hd : ContDiffOn ℝ ∞ (fun x => extDerivWithin Astar U x) U :=
    D.contDiff.comp_contDiffOn (hs.fderivWithin hU.uniqueDiffOn (by rw [ENat.coe_top_add_one]))
  have hds := coordinateHodgeStar_smooth_of_metric b (show ((n-(k+1))+1)+k=n by omega)
    g (fun x => extDerivWithin Astar U x) U hg hd
  exact (show ContDiffOn ℝ ∞ (fun _ : E => ((-1 : ℝ)^(n*(k+2)+1))) U from contDiffOn_const).smul hds

#print axioms metric_eq_toDual_iff_orthonormal
#print axioms coordinateHodgeStar_eq_of_oriented_frames
#print axioms metricCodifferentialWithin_smooth

end CannasHarness.Smooth.Ch17VariableHodgeStar
