import CannasHarness.Chapter30ActualPositivePencilPolynomial
import CannasHarness.Chapter30ActualBookReducedAffineWeight

/-! The genuine Duistermaat–Heckman local reduced-volume
polynomial on an original quotient chart. A real inverse
chart derivative transports genuine nondegeneracy; reindexing
the actual ordered coordinate basis preserves its determinant. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 29000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Manifold Matrix
open scoped ContDiff Manifold BigOperators Polynomial
namespace CannasHarness.Smooth.Ch30BookCircle

section PairTensor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Alt2" => (E [⋀^Fin 2]→L[ℝ] ℝ)

private def bookActualTensorBilin (A : Alt2) : LinearMap.BilinForm ℝ E :=
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)
  (ContinuousLinearMap.coeLM ℝ (M:=E) (N₃:=ℝ)).comp
    (C.symm.toLinearEquiv.toLinearMap.comp A.curryLeft.toLinearMap)

private theorem actual_tensor_bilin_eval (A : Alt2) (u v : E) :
    bookActualTensorBilin A u v=A ![u,v] := by
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)
  exact congrArg (fun f : E [⋀^Fin 1]→L[ℝ] ℝ => f ![v]) (C.apply_symm_apply (A.curryLeft u))

private theorem actual_tensor_bilin_skew (A : Alt2) (u v : E) :
    bookActualTensorBilin A u v= -bookActualTensorBilin A v u := by
  rw [actual_tensor_bilin_eval,actual_tensor_bilin_eval]
  have h := A.toAlternatingMap.map_swap ![v,u] (show (0:Fin 2)≠1 by decide)
  have he : (![v,u] : Fin 2→E) ∘ Equiv.swap 0 1=![u,v] := by
    funext i
    fin_cases i <;> rfl
  change A (![v,u] ∘ Equiv.swap 0 1)= -A ![v,u] at h
  rw [he] at h
  exact h

private theorem actual_tensor_bilin_sub_smul (A C : Alt2) (t : ℝ) :
    bookActualTensorBilin (A-t•C)=bookActualTensorBilin A-t•bookActualTensorBilin C := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  simp only [actual_tensor_bilin_eval,LinearMap.sub_apply,LinearMap.smul_apply,
    ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem actual_tensor_chart_bilin_nondegenerate (w : Form E M 2)
    (hw : w.IsNondegenerate) (b : M) (y : E) (hy : y∈(chartAt E b).target) :
    ∀ u, (∀ v, bookActualTensorBilin (Form.inChart w b y) u v=0)→u=0 := by
  let e := (chartAt E b).symm
  let L := (mdifferentiable_chart (I:=𝓘(ℝ,E)) b).symm.mfderiv hy
  have hVal (u v : E) :
      bookActualTensorBilin (Form.inChart w b y) u v=Form.eval₂ w (e y) (L u) (L v) := by
    rw [actual_tensor_bilin_eval]
    change w (e y) ((L:E→E) ∘ ![u,v])=w (e y) ![L u,L v]
    congr 1
    funext i
    fin_cases i <;> rfl
  intro u hu
  apply L.injective
  rw [_root_.map_zero]
  apply hw (e y) (L u)
  intro v
  obtain ⟨v,rfl⟩ := L.surjective v
  exact (hVal u v).symm.trans (hu v)

end PairTensor

def bookChartPairReindex (n : ℕ) : PairIndex n ≃ Fin (2*n) :=
  Fintype.equivFinOfCardEq (by simp [PairIndex,mul_comm])

private def bookChartPairedBasis (n : ℕ) : Basis (PairIndex n) ℝ (RealCoordinates (2*n)) :=
  (bookLiouvilleStandardBasis n).reindex (bookChartPairReindex n).symm

section Chart

variable {n : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (RealCoordinates (2*n)) B]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ B]
local notation "E" => RealCoordinates (2*n)
local notation "Alt2" => (E [⋀^Fin 2]→L[ℝ] ℝ)
variable {c : ℝ}
local notation "I" => Ioo (-c) c

private theorem actual_chart_pair_reindex_det (A : Alt2) :
    (LinearMap.BilinForm.toMatrix (bookChartPairedBasis n) (bookActualTensorBilin A)).det =
      (bookLiouvilleSkew (bookLiouvilleStandardBasis n) A).det := by
  let e := bookChartPairReindex n
  let K := bookLiouvilleSkew (bookLiouvilleStandardBasis n) A
  have h : LinearMap.BilinForm.toMatrix (bookChartPairedBasis n) (bookActualTensorBilin A) =
      Matrix.reindex e.symm e.symm K := by
    ext i j
    simp [bookLiouvilleSkew,K,e,bookChartPairedBasis,Matrix.reindex_apply,actual_tensor_bilin_eval]
  rw [h,Matrix.det_reindex_self]

/-- The output is a specified polynomial in the original clock,
for the actual unmodified original quotient chart. -/
def bookNativeChartReducedDensityPolynomial (omega β : Form E B 2) (b : B) (y : E) :
    ℝ[X] :=
  bookPositivePairedAffinePolynomial
    (bookActualTensorBilin (Form.inChart omega b y))
    (bookActualTensorBilin (Form.inChart β b y)) (bookChartPairedBasis n)

omit [IsManifold 𝓘(ℝ,E) ∞ B] in
theorem book_native_chart_reduced_density_polynomial_degree (omega β : Form E B 2) (b : B) (y : E) :
    (bookNativeChartReducedDensityPolynomial (n:=n) omega β b y).natDegree≤n :=
  book_positive_paired_affine_degree .. 

theorem actual_book_reduced_chart_density_eq_polynomial (hc : 0<c)
    (omega β : Form E B 2) (b : B) (y : E) (hy : y∈(chartAt E b).target)
    (wred : I→SymplecticForm E B) (hred : ∀ t, (wred t).form=omega-(t:ℝ)•β) :
    ∀ t∈I, bookReducedAffineChartCoefficient (n:=n) omega β b (y,t) =
      (bookNativeChartReducedDensityPolynomial (n:=n) omega β b y).eval t := by
  let A := Form.inChart omega b y
  let C := Form.inChart β b y
  let D := bookActualTensorBilin A
  let F := bookActualTensorBilin C
  have hN (t : ℝ) (ht : t∈I) : ∀ u, (∀ v, (D-t•F) u v=0)→u=0 := by
    let w := wred ⟨t,ht⟩
    have hA : Form.inChart w.form b y=A-t•C := by
      rw [hred (⟨t,ht⟩:I)]
      rfl
    unfold D F
    rw [←actual_tensor_bilin_sub_smul,←hA]
    exact actual_tensor_chart_bilin_nondegenerate w.form w.isSymplectic.2.2 b y hy
  intro t ht
  have h := book_nondegenerate_affine_pencil_density_polynomial D F (bookChartPairedBasis n)
    (actual_tensor_bilin_skew A) (actual_tensor_bilin_skew C) I isPreconnected_Ioo
    ⟨neg_lt_zero.mpr hc,hc⟩ hN t ht
  change Real.sqrt (LinearMap.BilinForm.toMatrix (bookChartPairedBasis n)
    (bookActualTensorBilin A-t•bookActualTensorBilin C)).det =
      (bookNativeChartReducedDensityPolynomial (n:=n) omega β b y).eval t at h
  rw [←actual_tensor_bilin_sub_smul,actual_chart_pair_reindex_det] at h
  exact h

end Chart

#print axioms book_native_chart_reduced_density_polynomial_degree
#print axioms actual_book_reduced_chart_density_eq_polynomial
end CannasHarness.Smooth.Ch30BookCircle
