import CannasHarness.Chapter17ActualKodairaThurstonLiteralSingularChains
import Mathlib.Tactic.Linarith

/-! Actual concatenation is a singular triangle boundary, not an
extra presentation relation imposed on a path group. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8300000

noncomputable section
open Set Function
open scoped BigOperators unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

def ktSingularClockPoint {n : ℕ} (w : Fin (n+1) → I) (x : KTSingularDelta n) : I :=
  ⟨∑ j, (w j : ℝ) * x.1 j, by
    constructor
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (w j).2.1 (x.2.1 j)
    · calc
        _ ≤ ∑ j, x.1 j := Finset.sum_le_sum fun j _ => by
          nlinarith only [mul_nonneg (sub_nonneg.mpr (w j).2.2) (x.2.1 j)]
        _ = 1 := x.2.2⟩

def ktSingularClock {n : ℕ} (w : Fin (n+1) → I) : C(KTSingularDelta n,I) where
  toFun := ktSingularClockPoint w
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)

theorem ktSingularClock_on_coface {n : ℕ} (w : Fin (n+2) → I) (i : Fin (n+2)) (x : KTSingularDelta n) :
    ktSingularClock w (ktSingularCoface i x) = ktSingularClock (fun j => w (i.succAbove j)) x := by
  apply Subtype.ext
  change (∑ j, (w j : ℝ) * Fin.insertNth (α:=fun _ : Fin (n+2) => ℝ) i 0 x.1 j) =
    ∑ j, (w (i.succAbove j) : ℝ) * x.1 j
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,mul_zero,zero_add,Fin.insertNth_apply_succAbove]

theorem ktSingularClock_const {n : ℕ} (t : I) (x : KTSingularDelta n) :
    ktSingularClock (fun _ => t) x = t := by
  apply Subtype.ext
  change ∑ j, (t:ℝ) * x.1 j = (t:ℝ)
  rw [← Finset.mul_sum,x.2.2,mul_one]

def ktSingularEdgeClock : C(KTSingularDelta 1,I) :=
  ktSingularClock ![0,1]

theorem ktSingularEdgeClock_val (x : KTSingularDelta 1) :
    (ktSingularEdgeClock x : ℝ) = x.1 1 := by
  change ∑ j : Fin 2, ((![0,1] : Fin 2 → I) j : ℝ) * x.1 j = x.1 1
  norm_num [Fin.sum_univ_two]

theorem ktSingularEdgeClock_stdEquiv (x : KTSingularDelta 1) :
    ktSingularEdgeClock x = stdSimplexEquivIcc ℝ x :=
  Subtype.ext (ktSingularEdgeClock_val x)

def ktSingularEdgeParam : C(I,KTSingularDelta 1) where
  toFun := (stdSimplexEquivIcc ℝ).symm
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_subtype_val

def ktSingularEdgeHomeomorph : KTSingularDelta 1 ≃ₜ I where
  toEquiv := stdSimplexEquivIcc ℝ
  continuous_toFun := by
    convert ktSingularEdgeClock.continuous using 1
    exact funext fun x => (ktSingularEdgeClock_stdEquiv x).symm
  continuous_invFun := ktSingularEdgeParam.continuous

theorem ktSingularEdgeClock_zero : ktSingularEdgeClock (ktSingularVertex 1 0) = 0 := by
  rw [ktSingularEdgeClock_stdEquiv]
  exact stdSimplexEquivIcc_zero ℝ

theorem ktSingularEdgeClock_one : ktSingularEdgeClock (ktSingularVertex 1 1) = 1 := by
  rw [ktSingularEdgeClock_stdEquiv]
  exact stdSimplexEquivIcc_one ℝ

def ktSingularPathEdge {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) : KTSingularSimplex X 1 :=
  p.toContinuousMap.comp ktSingularEdgeClock

def ktSingularEdgePath {X : Type*} [TopologicalSpace X] (smp : KTSingularSimplex X 1) :
    Path (smp (ktSingularVertex 1 0)) (smp (ktSingularVertex 1 1)) where
  toContinuousMap := smp.comp ktSingularEdgeParam
  source' := by
    change smp ((stdSimplexEquivIcc ℝ).symm 0) = _
    rw [← stdSimplexEquivIcc_zero ℝ,Equiv.symm_apply_apply]
    rfl
  target' := by
    change smp ((stdSimplexEquivIcc ℝ).symm 1) = _
    rw [← stdSimplexEquivIcc_one ℝ,Equiv.symm_apply_apply]
    rfl

theorem ktSingularPathEdge_edgePath {X : Type*} [TopologicalSpace X] (smp : KTSingularSimplex X 1) :
    ktSingularPathEdge (ktSingularEdgePath smp) = smp := by
  apply ContinuousMap.ext
  intro u
  change smp ((stdSimplexEquivIcc ℝ).symm (ktSingularEdgeClock u)) = smp u
  rw [ktSingularEdgeClock_stdEquiv,Equiv.symm_apply_apply]

theorem ktSingularBoundaryOne_path {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) :
    ktSingularBoundaryOne X (FreeAbelianGroup.of (ktSingularPathEdge p)) =
      FreeAbelianGroup.of (ktSingularConstant 0 y) - FreeAbelianGroup.of (ktSingularConstant 0 x) := by
  rw [ktSingularBoundaryOne_generator]
  change FreeAbelianGroup.of (ktSingularConstant 0 (p (ktSingularEdgeClock (ktSingularVertex 1 1)))) -
    FreeAbelianGroup.of (ktSingularConstant 0 (p (ktSingularEdgeClock (ktSingularVertex 1 0)))) = _
  rw [ktSingularEdgeClock_zero,ktSingularEdgeClock_one,p.source,p.target]

def ktSingularHalf : I := ⟨1/2,by norm_num⟩
def ktSingularThreeWeights : Fin 3 → I := ![0,ktSingularHalf,1]

def ktSingularConcatTriangle {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) : KTSingularSimplex X 2 :=
  (p.trans q).toContinuousMap.comp (ktSingularClock ktSingularThreeWeights)

private theorem ktSingularThreeClock_face_val (i : Fin 3) (a : KTSingularDelta 1) :
    (ktSingularClock ktSingularThreeWeights (ktSingularCoface i a) : ℝ) =
      match i.val with
      | 0 => (1+a.1 1)/2
      | 1 => a.1 1
      | _ => a.1 1/2 := by
  rw [ktSingularClock_on_coface]
  have hSum : (∑ i : Fin 2, a.1 i) = 1 := a.2.2
  rw [Fin.sum_univ_two] at hSum
  fin_cases i <;>
    change (∑ j : Fin 2, (ktSingularThreeWeights (Fin.succAbove _ j) : ℝ) * a.1 j) = _
  · rw [Fin.sum_univ_two]
    change (1/2:ℝ)*a.1 0 + 1*a.1 1 = (1+a.1 1)/2
    linarith only [hSum]
  · rw [Fin.sum_univ_two]
    change (0:ℝ)*a.1 0 + 1*a.1 1 = a.1 1
    ring
  · rw [Fin.sum_univ_two]
    change (0:ℝ)*a.1 0 + (1/2:ℝ)*a.1 1 = a.1 1/2
    ring

theorem ktSingularConcatTriangle_face_middle {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) :
    ktSingularFace (ktSingularConcatTriangle p q) 1 = ktSingularPathEdge (p.trans q) := by
  apply ContinuousMap.ext
  intro a
  change (p.trans q) (ktSingularClock ktSingularThreeWeights (ktSingularCoface 1 a)) =
    (p.trans q) (ktSingularEdgeClock a)
  congr 1
  apply Subtype.ext
  rw [ktSingularThreeClock_face_val,ktSingularEdgeClock_val]
  rfl

theorem ktSingularConcatTriangle_face_last {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) :
    ktSingularFace (ktSingularConcatTriangle p q) 2 = ktSingularPathEdge p := by
  apply ContinuousMap.ext
  intro a
  let u := ktSingularClock ktSingularThreeWeights (ktSingularCoface (2:Fin 3) a)
  let v := ktSingularEdgeClock a
  have hval : (u:ℝ) = (v:ℝ)/2 := by
    unfold u v
    rw [ktSingularThreeClock_face_val,ktSingularEdgeClock_val]
    rfl
  change (p.trans q) u = p v
  have hu : (u:ℝ) ≤ 1/2 := by linarith only [hval,v.2.2]
  have he := Path.extend_trans_of_le_half p q hu
  have hv : 2*(u:ℝ) = v := by linarith only [hval]
  rwa [hv,Path.extend_apply,Path.extend_apply] at he

theorem ktSingularConcatTriangle_face_first {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) :
    ktSingularFace (ktSingularConcatTriangle p q) 0 = ktSingularPathEdge q := by
  apply ContinuousMap.ext
  intro a
  let u := ktSingularClock ktSingularThreeWeights (ktSingularCoface (0:Fin 3) a)
  let v := ktSingularEdgeClock a
  have hval : (u:ℝ) = (1+(v:ℝ))/2 := by
    unfold u v
    rw [ktSingularThreeClock_face_val,ktSingularEdgeClock_val]
    rfl
  change (p.trans q) u = q v
  have hu : (1:ℝ)/2 ≤ u := by linarith only [hval,v.2.1]
  have he := Path.extend_trans_of_half_le p q hu
  have hv : 2*(u:ℝ)-1 = v := by linarith only [hval]
  rwa [hv,Path.extend_apply,Path.extend_apply] at he

theorem ktSingularConcat_is_actual_boundary {X : Type*} [TopologicalSpace X] {x y z : X}
    (p : Path x y) (q : Path y z) :
    ktSingularBoundaryTwo X (FreeAbelianGroup.of (ktSingularConcatTriangle p q)) =
      FreeAbelianGroup.of (ktSingularPathEdge p) + FreeAbelianGroup.of (ktSingularPathEdge q) -
        FreeAbelianGroup.of (ktSingularPathEdge (p.trans q)) := by
  rw [ktSingularBoundaryTwo_generator,ktSingularConcatTriangle_face_first,
    ktSingularConcatTriangle_face_middle,ktSingularConcatTriangle_face_last]
  abel

theorem ktSingularConstantEdge_is_actual_boundary {X : Type*} [TopologicalSpace X] (x : X) :
    ktSingularBoundaryTwo X (FreeAbelianGroup.of (ktSingularConstant 2 x)) =
      FreeAbelianGroup.of (ktSingularConstant 1 x) := by
  have hf (i : Fin 3) : ktSingularFace (ktSingularConstant 2 x) i = ktSingularConstant 1 x := by
    apply ContinuousMap.ext
    intro _
    rfl
  rw [ktSingularBoundaryTwo_generator,hf,hf,hf,sub_self,zero_add]

#print axioms ktSingularEdgeHomeomorph
#print axioms ktSingularPathEdge_edgePath
#print axioms ktSingularBoundaryOne_path
#print axioms ktSingularConcat_is_actual_boundary
#print axioms ktSingularConstantEdge_is_actual_boundary

end CannasHarness.Ch17ActualKodairaThurston
