import CannasHarness.CodexAIGCChapter30NativeTwoFormDecomposition

/-! Genuine native wedge commutation and real linearity in the degrees
needed for connection transgression. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000

noncomputable section
open scoped BigOperators
open Set Filter Module
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight

namespace CannasHarness.Smooth.NativeConnectionComparison

section Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem wedgeTwo_commute_covector {k : ℕ} (A : NativeAlt E 2) (a : E →L[ℝ] ℝ) (B : NativeAlt E k) :
    wedgeTwo A (wedgeCovector a B) = wedgeCovector a (wedgeTwo A B) := by
  let L := wedgeTwoLeft (wedgeCovector a B)
  let R := (wedgeCovector_rightLinear a).comp (wedgeTwoLeft B)
  let b := Module.finBasis ℝ E
  have H := twoForm_decompose b A
  change L A = R A
  rw [H,_root_.map_smul,_root_.map_smul]
  congr 1
  rw [_root_.map_sum,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.map_sum,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [_root_.map_smul,_root_.map_smul]
  exact congrArg (fun q : NativeAlt E (k+1+2) => A ![b i,b j] • q)
    (wedgeTwo_decomposable_commute (dualCoord b i) (dualCoord b j) a B)

theorem wedgeTwo_commute_two {k : ℕ} (A C : NativeAlt E 2) (B : NativeAlt E k) :
    wedgeTwo A (wedgeTwo C B) = wedgeTwo C (wedgeTwo A B) := by
  let L := (wedgeTwoRight A).comp (wedgeTwoLeft B)
  let R := wedgeTwoLeft (wedgeTwo A B)
  let b := Module.finBasis ℝ E
  have H := twoForm_decompose b C
  change L C = R C
  rw [H,_root_.map_smul,_root_.map_smul]
  congr 1
  rw [_root_.map_sum,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [_root_.map_sum,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [_root_.map_smul,_root_.map_smul]
  let a := dualCoord b i
  let d := dualCoord b j
  have he : wedgeTwo A (wedgeTwo (covectorVolume 2 ![a,d]) B) =
      wedgeTwo (covectorVolume 2 ![a,d]) (wedgeTwo A B) := by
    rw [wedgeTwo_covectorVolume_two,wedgeTwo_covectorVolume_two,wedgeTwo_commute_covector,
      wedgeTwo_commute_covector]
  exact congrArg (fun q : NativeAlt E (k+2+2) => C ![b i,b j] • q) he

omit [FiniteDimensional ℝ E] in
theorem covectorWedge_horizontal {k : ℕ} (x : E) (a : E →L[ℝ] ℝ) (B : NativeAlt E k)
    (ha : a x = 0) (hB : HorizontalAt x B) : HorizontalAt x (wedgeCovector a B) := by
  intro v i hi
  rw [wedgeCovector_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases he : i = j
  · subst j
    rw [hi,ha,zero_mul,mul_zero]
  · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (y := j) he
    have hz : j.removeNth v k = x := by rwa [Fin.removeNth_apply,hk]
    rw [hB _ _ hz,mul_zero,mul_zero]

omit [FiniteDimensional ℝ E] in
theorem wedgeTwo_unit (A : NativeAlt E 2) :
    wedgeTwo A (constOfIsEmpty ℝ E (Fin 0) 1) = A := by
  ext v
  have h : (![v 0,v 1] : Fin 2 → E) = v := by
    funext j
    fin_cases j <;> rfl
  rw [← h,wedgeTwo_apply,Fin.sum_univ_two,Fin.sum_univ_one,Fin.sum_univ_one]
  have h0 : (0:Fin 2).removeNth (![v 0,v 1] : Fin 2 → E) = ![v 1] := by
    funext j
    fin_cases j
    rfl
  have h1 : (1:Fin 2).removeNth (![v 0,v 1] : Fin 2 → E) = ![v 0] := by
    funext j
    fin_cases j
    rfl
  rw [h0,h1]
  change (1/2:ℝ) * ((-1:ℝ)^(0:ℕ)*((-1:ℝ)^(0:ℕ)*(A ![v 0,v 1]*1)) +
    (-1:ℝ)^(1:ℕ)*((-1:ℝ)^(0:ℕ)*(A ![v 1,v 0]*1))) = A ![v 0,v 1]
  rw [alternatingTwo_flip]
  ring

end Tensor

section Manifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

theorem formWedgeTwo_commute_covector {k : ℕ} (A : Form E M 2) (a : Form E M 1)
    (B : Form E M k) :
    formWedgeTwo A (nativeWedgeOne a B) = nativeWedgeOne a (formWedgeTwo A B) := by
  funext p
  let Ω : NativeAlt E 2 := A p
  let θ : NativeAlt E 1 := a p
  let β : NativeAlt E k := B p
  exact wedgeTwo_commute_covector Ω (nativeOneCovector θ) β

theorem formWedgeTwo_commute_two {k : ℕ} (A C : Form E M 2) (B : Form E M k) :
    formWedgeTwo A (formWedgeTwo C B) = formWedgeTwo C (formWedgeTwo A B) := by
  funext p
  let Ω : NativeAlt E 2 := A p
  let Φ : NativeAlt E 2 := C p
  let β : NativeAlt E k := B p
  exact wedgeTwo_commute_two Ω Φ β

omit [FiniteDimensional ℝ E] in
theorem formWedgeTwo_unit (A : Form E M 2) :
    formWedgeTwo A (nativeFunctionForm (fun _ : M => 1)) = A := by
  funext p
  let Ω : NativeAlt E 2 := A p
  exact wedgeTwo_unit Ω

omit [FiniteDimensional ℝ E] in
theorem nativeWedgeOne_horizontal {k : ℕ} {a : NativeCircleAction E M}
    {A : Form E M 1} {B : Form E M k} (hA : a.Horizontal A) (hB : a.Horizontal B) :
    a.Horizontal (nativeWedgeOne A B) := by
  intro p
  let θ : NativeAlt E 1 := A p
  let β : NativeAlt E k := B p
  apply covectorWedge_horizontal (a.generator p) (nativeOneCovector θ) β ?_ (hB p)
  rw [nativeOneCovector_apply]
  exact hA p _ 0 rfl

omit [FiniteDimensional ℝ E] in
def formWedgeTwoLeft {k : ℕ} (B : Form E M k) : Form E M 2 →ₗ[ℝ] Form E M (k+2) where
  toFun A := formWedgeTwo A B
  map_add' A C := by
    funext p
    let β : NativeAlt E k := B p
    exact (wedgeTwoLeft β).map_add (A p) (C p)
  map_smul' r A := by
    funext p
    let β : NativeAlt E k := B p
    exact (wedgeTwoLeft β).map_smul r (A p)

omit [FiniteDimensional ℝ E] in
def formWedgeTwoRight {k : ℕ} (A : Form E M 2) : Form E M k →ₗ[ℝ] Form E M (k+2) where
  toFun B := formWedgeTwo A B
  map_add' B C := by
    funext p
    let Ω : NativeAlt E 2 := A p
    exact (wedgeTwoRight Ω).map_add (B p) (C p)
  map_smul' r B := by
    funext p
    let Ω : NativeAlt E 2 := A p
    exact (wedgeTwoRight Ω).map_smul r (B p)

omit [FiniteDimensional ℝ E] in
def nativeWedgeOneLeft {k : ℕ} (B : Form E M k) : Form E M 1 →ₗ[ℝ] Form E M (k+1) where
  toFun A := nativeWedgeOne A B
  map_add' A C := by
    funext p
    let β : NativeAlt E k := B p
    let L := (wedgeCovector_leftLinear β).comp nativeOneCovector.toLinearMap
    exact L.map_add (A p) (C p)
  map_smul' r A := by
    funext p
    let β : NativeAlt E k := B p
    let L := (wedgeCovector_leftLinear β).comp nativeOneCovector.toLinearMap
    exact L.map_smul r (A p)

omit [FiniteDimensional ℝ E] in
def nativeWedgeOneRight {k : ℕ} (A : Form E M 1) : Form E M k →ₗ[ℝ] Form E M (k+1) where
  toFun B := nativeWedgeOne A B
  map_add' B C := by
    funext p
    let θ : NativeAlt E 1 := A p
    exact (wedgeCovector_rightLinear (nativeOneCovector θ)).map_add (B p) (C p)
  map_smul' r B := by
    funext p
    let θ : NativeAlt E 1 := A p
    exact (wedgeCovector_rightLinear (nativeOneCovector θ)).map_smul r (B p)

end Manifold
end CannasHarness.Smooth.NativeConnectionComparison
