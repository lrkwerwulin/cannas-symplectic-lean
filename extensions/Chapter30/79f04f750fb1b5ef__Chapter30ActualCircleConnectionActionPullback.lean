import CannasHarness.Chapter30ActualCircleConnectionOrbitCovector
import CannasHarness.Chapter27NativeSmoothClosedPullback

/-! The normalized invariant original circle connection pulled back
by the actual joint action equals the base pullback plus the
group orbit covector at any fixed point. The group coefficient
is derived by the original action, not by a product trivialization. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

section Evaluation
variable {D H X M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace D X] [TopologicalSpace M] [ChartedSpace H M]

theorem actual_native_form_eval₁_pullback
    (f : X→M) (α : Form H M 1) (p : X) (u : D) :
    Form.eval₁ (Form.pullback f α : Form D X 1) p u =
      Form.eval₁ α (f p) ((show D→L[ℝ] H from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,H) f p) u) := by
  let L : D→L[ℝ] H := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,H) f p
  change α (f p) (fun j => L (![u] j))=α (f p) ![L u]
  congr 1
  funext j
  fin_cases j
  rfl
end Evaluation

variable {G F Z : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,ℝ×F)

local instance (priority := 10) actualCircleConnectionProductChart : ChartedSpace (ℝ×F) (G×Z) :=
  prodChartedSpace ℝ G F Z

theorem actualJointCircleAction_partial_derivatives
    (φ : SmoothAction ℝ G F Z) (q : G×Z) :
    let D : (ℝ×F)→L[ℝ] F := mfderiv IP IF (fun p : G×Z => φ.action p.1 p.2) q
    let A : ℝ→L[ℝ] F := mfderiv IR IF (fun g : G => φ.action g q.2) q.1
    let B : F→L[ℝ] F := mfderiv IF IF (φ.action q.1) q.2
    D=A.comp (ContinuousLinearMap.fst ℝ ℝ F)+B.comp (ContinuousLinearMap.snd ℝ ℝ F) := by
  dsimp only
  rw [modelWithCornersSelf_prod]
  exact mfderiv_prod_eq_add_comp (φ.smooth.mdifferentiableAt (by simp))

variable [LieGroup IR ∞ G]

/-- An actual connection evaluation after the joint action, as an
equality of genuine one-forms on the stock manifold product. -/
theorem actual_circle_connection_joint_action_pullback
    (φ : SmoothAction ℝ G F Z) (α : Form F Z 1)
    (hNorm : ∀ z : Z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v)
    (z₀ : Z) :
    let a : G×Z → Z := fun p => φ.action p.1 p.2
    let m : Form ℝ G 1 := Form.pullback (fun g : G => φ.action g z₀) α
    (Form.pullback a α : Form (ℝ×F) (G×Z) 1) =
      Form.pullback (Prod.fst : G×Z→G) m+Form.pullback (Prod.snd : G×Z→Z) α := by
  dsimp only
  let a : G×Z→Z := fun p=>φ.action p.1 p.2
  let o₀ : G→Z := fun g=>φ.action g z₀
  let m : Form ℝ G 1 := Form.pullback o₀ α
  funext q
  apply ContinuousAlternatingMap.ext
  intro w
  let u : ℝ×F := w 0
  have hw : w=![u] := by funext j; fin_cases j; rfl
  rw [hw]
  change Form.eval₁ (Form.pullback a α : Form (ℝ×F) (G×Z) 1) q u =
    Form.eval₁ (Form.pullback (Prod.fst : G×Z→G) m : Form (ℝ×F) (G×Z) 1) q u+
    Form.eval₁ (Form.pullback (Prod.snd : G×Z→Z) α : Form (ℝ×F) (G×Z) 1) q u
  let T : (ℝ×F)→L[ℝ] F := mfderiv IP IF a q
  let A : ℝ→L[ℝ] F := mfderiv IR IF (fun g : G=>φ.action g q.2) q.1
  let B : F→L[ℝ] F := mfderiv IF IF (φ.action q.1) q.2
  let C : ℝ→L[ℝ] F := mfderiv IR IF o₀ q.1
  let P : (ℝ×F)→L[ℝ] ℝ := mfderiv IP IR (Prod.fst : G×Z→G) q
  let Q : (ℝ×F)→L[ℝ] F := mfderiv IP IF (Prod.snd : G×Z→Z) q
  have hP : P=ContinuousLinearMap.fst ℝ ℝ F := by
    dsimp [P]
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  have hQ : Q=ContinuousLinearMap.snd ℝ ℝ F := by
    dsimp [Q]
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  have hT : T=A.comp (ContinuousLinearMap.fst ℝ ℝ F)+B.comp (ContinuousLinearMap.snd ℝ ℝ F) :=
    actualJointCircleAction_partial_derivatives φ q
  have hTu : T u=A u.1+B u.2 := congrArg (fun L : (ℝ×F)→L[ℝ] F => L u) hT
  have hG : Form.eval₁ α (φ.action q.1 q.2) (A u.1)=Form.eval₁ α (φ.action q.1 z₀) (C u.1) :=
    (actual_circle_connection_orbit_covector φ α hNorm hInv q.1 q.2 u.1).trans
      (actual_circle_connection_orbit_covector φ α hNorm hInv q.1 z₀ u.1).symm
  let L : F→L[ℝ] ℝ := nativeOneCovector (α (φ.action q.1 q.2))
  have hL (v : F) : L v=Form.eval₁ α (φ.action q.1 q.2) v :=
    nativeOneCovector_eval (E:=F) (α (φ.action q.1 q.2)) v
  have hEvA : Form.eval₁ (Form.pullback a α : Form (ℝ×F) (G×Z) 1) q u =
      Form.eval₁ α (φ.action q.1 q.2) (T u) := actual_native_form_eval₁_pullback a α q u
  have hEvM : Form.eval₁ (Form.pullback (Prod.fst : G×Z→G) m : Form (ℝ×F) (G×Z) 1) q u =
      Form.eval₁ α (φ.action q.1 z₀) (C (P u)) :=
    (actual_native_form_eval₁_pullback (Prod.fst : G×Z→G) m q u).trans
      (actual_native_form_eval₁_pullback o₀ α q.1 (P u))
  have hEvQ : Form.eval₁ (Form.pullback (Prod.snd : G×Z→Z) α : Form (ℝ×F) (G×Z) 1) q u =
      Form.eval₁ α q.2 (Q u) := actual_native_form_eval₁_pullback (Prod.snd : G×Z→Z) α q u
  rw [hEvA,hEvM,hEvQ,hTu,hP,hQ,← hL,map_add,hL,hL]
  exact congrArg₂ (·+·) hG (hInv q.1 q.2 u.2)

#print axioms actual_native_form_eval₁_pullback
#print axioms actualJointCircleAction_partial_derivatives
#print axioms actual_circle_connection_joint_action_pullback
end CannasHarness.Smooth.Ch30ActualCircleCoupling
