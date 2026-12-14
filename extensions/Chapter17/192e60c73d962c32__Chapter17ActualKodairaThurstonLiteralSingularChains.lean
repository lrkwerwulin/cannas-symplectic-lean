import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Path
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Ordinary integral singular chains in the three relevant degrees,
literally free on continuous maps from the closed standard simplices.
No available high-level singular-homology bundle is needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

noncomputable section
open Set Function
open scoped BigOperators unitInterval

namespace CannasHarness.Ch17ActualKodairaThurston

abbrev KTSingularDelta (n : ℕ) := stdSimplex ℝ (Fin (n+1))
abbrev KTSingularSimplex (X : Type*) [TopologicalSpace X] (n : ℕ) := C(KTSingularDelta n,X)
abbrev KTSingularChain (X : Type*) [TopologicalSpace X] (n : ℕ) := FreeAbelianGroup (KTSingularSimplex X n)

def ktSingularVertex (n : ℕ) (i : Fin (n+1)) : KTSingularDelta n :=
  ⟨Pi.single i 1,single_mem_stdSimplex ℝ i⟩

def ktSingularCofacePoint {n : ℕ} (i : Fin (n+2)) (x : KTSingularDelta n) :
    KTSingularDelta (n+1) := by
  refine ⟨Fin.insertNth (α:=fun _ : Fin (n+2) => ℝ) i 0 x.1, ?_⟩
  change (∀ j, 0 ≤ Fin.insertNth (α:=fun _ : Fin (n+2) => ℝ) i 0 x.1 j) ∧
    ∑ j, Fin.insertNth (α:=fun _ : Fin (n+2) => ℝ) i 0 x.1 j = 1
  constructor
  · rw [Fin.forall_iff_succAbove i]
    simpa only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] using
      And.intro (le_refl (0:ℝ)) x.2.1
  · rw [Fin.sum_univ_succAbove _ i]
    simpa only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,zero_add] using x.2.2

def ktSingularCoface {n : ℕ} (i : Fin (n+2)) : C(KTSingularDelta n,KTSingularDelta (n+1)) where
  toFun := ktSingularCofacePoint i
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    change Continuous (fun x : KTSingularDelta n => Fin.insertNth (α:=fun _ : Fin (n+2) => ℝ) i 0 x.1 j)
    induction j using i.succAboveCases with
    | x => simpa only [Fin.insertNth_apply_same] using (continuous_const (y:= (0:ℝ)))
    | p k => simpa only [Fin.insertNth_apply_succAbove,Function.comp_def] using
        ((continuous_apply k).comp (continuous_subtype_val : Continuous (Subtype.val : KTSingularDelta n → _)))

theorem ktSingularCoface_vertex {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    ktSingularCoface i (ktSingularVertex n j) = ktSingularVertex (n+1) (i.succAbove j) := by
  apply Subtype.ext
  funext k
  change Fin.insertNth (α:=fun _ : Fin (n+2) => ℝ) i 0 (Pi.single j (1:ℝ)) k =
    (Pi.single (i.succAbove j) (1:ℝ) : Fin (n+2) → ℝ) k
  induction k using i.succAboveCases with
  | x =>
    rw [Fin.insertNth_apply_same,Pi.single_eq_of_ne (Fin.succAbove_ne i j).symm]
  | p l =>
    rw [Fin.insertNth_apply_succAbove,Pi.single_apply,Pi.single_apply]
    simp only [Fin.succAbove_right_inj]

theorem ktSingularDelta_zero_eq (x : KTSingularDelta 0) :
    x = ktSingularVertex 0 0 := by
  apply Subtype.ext
  funext j
  have h0 : (∑ j : Fin 1, x.1 j) = 1 := x.2.2
  rw [Fin.sum_univ_one] at h0
  fin_cases j
  exact h0

def ktSingularConstant {X : Type*} [TopologicalSpace X] (n : ℕ) (x : X) :
    KTSingularSimplex X n := ContinuousMap.const _ x

def ktSingularFace {X : Type*} [TopologicalSpace X] {n : ℕ}
    (smp : KTSingularSimplex X (n+1)) (i : Fin (n+2)) : KTSingularSimplex X n :=
  smp.comp (ktSingularCoface i)

def ktSingularBoundaryOne (X : Type*) [TopologicalSpace X] :
    KTSingularChain X 1 →+ KTSingularChain X 0 :=
  FreeAbelianGroup.lift fun smp =>
    FreeAbelianGroup.of (ktSingularFace smp 0) - FreeAbelianGroup.of (ktSingularFace smp 1)

def ktSingularBoundaryTwo (X : Type*) [TopologicalSpace X] :
    KTSingularChain X 2 →+ KTSingularChain X 1 :=
  FreeAbelianGroup.lift fun smp => FreeAbelianGroup.of (ktSingularFace smp 0) -
    FreeAbelianGroup.of (ktSingularFace smp 1) + FreeAbelianGroup.of (ktSingularFace smp 2)

theorem ktSingularFace_zero_eval {X : Type*} [TopologicalSpace X]
    (smp : KTSingularSimplex X 1) (i : Fin 2) :
    ktSingularFace smp i = ktSingularConstant 0 (smp (ktSingularVertex 1 (i.succAbove 0))) := by
  apply ContinuousMap.ext
  intro x
  rw [ktSingularDelta_zero_eq x]
  exact congrArg smp (ktSingularCoface_vertex i (0:Fin 1))

theorem ktSingularBoundaryOne_generator {X : Type*} [TopologicalSpace X] (smp : KTSingularSimplex X 1) :
    ktSingularBoundaryOne X (FreeAbelianGroup.of smp) =
      FreeAbelianGroup.of (ktSingularConstant 0 (smp (ktSingularVertex 1 1))) -
        FreeAbelianGroup.of (ktSingularConstant 0 (smp (ktSingularVertex 1 0))) := by
  rw [ktSingularBoundaryOne,FreeAbelianGroup.lift_apply_of,ktSingularFace_zero_eval,ktSingularFace_zero_eval]
  rfl

theorem ktSingularBoundaryTwo_generator {X : Type*} [TopologicalSpace X] (smp : KTSingularSimplex X 2) :
    ktSingularBoundaryTwo X (FreeAbelianGroup.of smp) =
      FreeAbelianGroup.of (ktSingularFace smp 0) - FreeAbelianGroup.of (ktSingularFace smp 1) +
        FreeAbelianGroup.of (ktSingularFace smp 2) :=
  FreeAbelianGroup.lift_apply_of _ _

theorem ktSingularFace_eval_vertex {X : Type*} [TopologicalSpace X] {n : ℕ}
    (smp : KTSingularSimplex X (n+1)) (i : Fin (n+2)) (j : Fin (n+1)) :
    ktSingularFace smp i (ktSingularVertex n j) = smp (ktSingularVertex (n+1) (i.succAbove j)) :=
  congrArg smp (ktSingularCoface_vertex i j)

theorem ktSingularBoundaryOne_comp_two (X : Type*) [TopologicalSpace X] :
    (ktSingularBoundaryOne X).comp (ktSingularBoundaryTwo X) = 0 := by
  apply FreeAbelianGroup.lift_ext
  intro smp
  rw [AddMonoidHom.comp_apply,ktSingularBoundaryTwo_generator,map_add,map_sub]
  simp only [ktSingularBoundaryOne_generator,ktSingularFace_eval_vertex,AddMonoidHom.zero_apply]
  have h00 : (0:Fin 3).succAbove (0:Fin 2) = 1 := by decide
  have h01 : (0:Fin 3).succAbove (1:Fin 2) = 2 := by decide
  have h10 : (1:Fin 3).succAbove (0:Fin 2) = 0 := by decide
  have h11 : (1:Fin 3).succAbove (1:Fin 2) = 2 := by decide
  have h20 : (2:Fin 3).succAbove (0:Fin 2) = 0 := by decide
  have h21 : (2:Fin 3).succAbove (1:Fin 2) = 1 := by decide
  rw [h00,h01,h10,h11,h20,h21]
  abel

abbrev KTSingularCyclesOne (X : Type*) [TopologicalSpace X] :=
  (ktSingularBoundaryOne X).ker

def ktSingularBoundaryIntoCycles (X : Type*) [TopologicalSpace X] :
    KTSingularChain X 2 →+ KTSingularCyclesOne X :=
  (ktSingularBoundaryTwo X).codRestrict (ktSingularBoundaryOne X).ker fun c =>
    DFunLike.congr_fun (ktSingularBoundaryOne_comp_two X) c

/-- Ordinary first integral singular homology as the literal
kernel/image quotient of the previously defined singular chains. -/
abbrev KTLiteralSingularHOne (X : Type*) [TopologicalSpace X] :=
  KTSingularCyclesOne X ⧸ (ktSingularBoundaryIntoCycles X).range

def ktSingularHOneClass (X : Type*) [TopologicalSpace X] :
    KTSingularCyclesOne X →+ KTLiteralSingularHOne X :=
  QuotientAddGroup.mk' (ktSingularBoundaryIntoCycles X).range

#print axioms ktSingularCoface_vertex
#print axioms ktSingularBoundaryOne_generator
#print axioms ktSingularBoundaryTwo_generator
#print axioms ktSingularBoundaryOne_comp_two
#print axioms ktSingularBoundaryIntoCycles
#print axioms ktSingularHOneClass

end CannasHarness.Ch17ActualKodairaThurston
