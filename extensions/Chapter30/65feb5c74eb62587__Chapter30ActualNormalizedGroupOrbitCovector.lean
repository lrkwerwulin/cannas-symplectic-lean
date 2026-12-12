import CannasHarness.Chapter30ActualCircleCurvatureHorizontal
import CannasHarness.Chapter30ActualVectorBandConnection

/-! Orbit covectors of an invariant normalized one-form are
independent of the point of the total space, in actual native
group/level charts and arbitrary finite rank. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch27NativePullback

variable {D G F Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IG" => 𝓘(ℝ,D)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,D×F)

/-- The true left-translation derivative calibrates an arbitrary
group-direction orbit covector of the actual normalized form. -/
theorem actual_normalized_group_orbit_covector
    (φ : SmoothAction D G F Z) (α : Form F Z 1) (c : D→L[ℝ]ℝ)
    (hNorm : ∀ z (X : D), Form.eval₁ α z (φ.fundamental X z)=c X)
    (hInv : ∀ g z (u : F),
      let L : F→L[ℝ]F := mfderiv IF IF (φ.action g) z
      Form.eval₁ α (φ.action g z) (L u)=Form.eval₁ α z u)
    (g : G) (z : Z) (X : D) :
    let T : D→L[ℝ]F := mfderiv IG IF (fun h : G => φ.action h z) g
    let L : D→L[ℝ]D := mfderiv IG IG (fun h : G => g⁻¹*h) g
    Form.eval₁ α (φ.action g z) (T X)=c (L X) := by
  let o : G→Z := fun h => φ.action h z
  let a : Z→Z := φ.action g
  let l : G→G := fun h => g⁻¹*h
  let k : G→Z := o ∘ l
  have ho : ContMDiff IG IF ∞ o := φ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have ha : ContMDiff IF IF ∞ a := φ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hl : ContMDiff IG IG ∞ l := contMDiff_const.mul contMDiff_id
  have hk : ContMDiff IG IF ∞ k := ho.comp hl
  have hlg : l g=1 := inv_mul_cancel g
  have hkg : k g=z := (congrArg o hlg).trans (φ.one z)
  have hAo : a ∘ k=o := funext fun h => by
    change φ.action g (φ.action (g⁻¹*h) z)=φ.action h z
    rw [←φ.mul,mul_inv_cancel_left]
  let T : D→L[ℝ]F := mfderiv IG IF o g
  let L : D→L[ℝ]D := mfderiv IG IG l g
  let K : D→L[ℝ]F := mfderiv IG IF k g
  let A : F→L[ℝ]F := mfderiv IF IF a z
  let O : D→L[ℝ]F := mfderiv IG IF o 1
  let O' : D→L[ℝ]F := mfderiv IG IF o (l g)
  let A' : F→L[ℝ]F := mfderiv IF IF a (k g)
  have hO' : O'=O := congrArg (fun h : G => (show D→L[ℝ]F from mfderiv IG IF o h)) hlg
  have hA' : A'=A := congrArg (fun p : Z => (show F→L[ℝ]F from mfderiv IF IF a p)) hkg
  have hK' : K=O'.comp L := mfderiv_comp g (ho.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))
  have hK : K=O.comp L := hK'.trans (congrArg (fun L₀ : D→L[ℝ]F => L₀.comp L) hO')
  have hT' := mfderiv_comp g (ha.mdifferentiableAt (by simp)) (hk.mdifferentiableAt (by simp))
  rw [hAo] at hT'
  have hT₀ : T=A'.comp K := hT'
  have hT : T=A.comp K := hT₀.trans (congrArg (fun A₀ : F→L[ℝ]F => A₀.comp K) hA')
  change Form.eval₁ α (φ.action g z) (T X)=c (L X)
  rw [hT,hK]
  exact (hInv g z (O (L X))).trans (hNorm z (L X))

instance (priority := 10) actualNormalizedGroupProductChart : ChartedSpace (D×F) (G×Z) :=
  prodChartedSpace D G F Z

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem actual_normalized_group_joint_action_derivative
    (φ : SmoothAction D G F Z) (q : G×Z) :
    let T : (D×F)→L[ℝ]F := mfderiv IP IF (fun q : G×Z => φ.action q.1 q.2) q
    let A : D→L[ℝ]F := mfderiv IG IF (fun g : G => φ.action g q.2) q.1
    let B : F→L[ℝ]F := mfderiv IF IF (φ.action q.1) q.2
    T=A.comp (ContinuousLinearMap.fst ℝ D F)+B.comp (ContinuousLinearMap.snd ℝ D F) := by
  dsimp only
  rw [modelWithCornersSelf_prod]
  exact mfderiv_prod_eq_add_comp (φ.smooth.mdifferentiableAt (by simp))

/-- Exact sum splitting of the native joint action pullback. The
group term comes from one true orbit, not a supplied form or model. -/
theorem actual_normalized_group_joint_action_pullback
    (φ : SmoothAction D G F Z) (α : Form F Z 1) (c : D→L[ℝ]ℝ)
    (hNorm : ∀ z (X : D), Form.eval₁ α z (φ.fundamental X z)=c X)
    (hInv : ∀ g z (u : F),
      let L : F→L[ℝ]F := mfderiv IF IF (φ.action g) z
      Form.eval₁ α (φ.action g z) (L u)=Form.eval₁ α z u)
    (z₀ : Z) :
    let a : G×Z→Z := fun q => φ.action q.1 q.2
    let m : Form D G 1 := Form.pullback (fun g : G => φ.action g z₀) α
    (Form.pullback a α : Form (D×F) (G×Z) 1)=
      Form.pullback (E:=D×F) (Prod.fst : G×Z→G) m+Form.pullback (E:=D×F) (Prod.snd : G×Z→Z) α := by
  let a : G×Z→Z := fun q => φ.action q.1 q.2
  let o₀ : G→Z := fun g => φ.action g z₀
  let m : Form D G 1 := Form.pullback o₀ α
  funext q
  apply ContinuousAlternatingMap.ext
  intro w
  let u : D×F := w 0
  have hw : w=![u] := by funext j; fin_cases j; rfl
  rw [hw]
  change Form.eval₁ (Form.pullback a α : Form (D×F) (G×Z) 1) q u=
    Form.eval₁ (Form.pullback (E:=D×F) (Prod.fst : G×Z→G) m) q u+
    Form.eval₁ (Form.pullback (E:=D×F) (Prod.snd : G×Z→Z) α) q u
  let T : (D×F)→L[ℝ]F := mfderiv IP IF a q
  let A : D→L[ℝ]F := mfderiv IG IF (fun g : G => φ.action g q.2) q.1
  let B : F→L[ℝ]F := mfderiv IF IF (φ.action q.1) q.2
  let C : D→L[ℝ]F := mfderiv IG IF o₀ q.1
  let P : (D×F)→L[ℝ]D := mfderiv IP IG (Prod.fst : G×Z→G) q
  let Q : (D×F)→L[ℝ]F := mfderiv IP IF (Prod.snd : G×Z→Z) q
  have hP : P=ContinuousLinearMap.fst ℝ D F := by
    dsimp [P]
    rw [modelWithCornersSelf_prod]
    exact mfderiv_fst
  have hQ : Q=ContinuousLinearMap.snd ℝ D F := by
    dsimp [Q]
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  have hT : T=A.comp (ContinuousLinearMap.fst ℝ D F)+B.comp (ContinuousLinearMap.snd ℝ D F) :=
    actual_normalized_group_joint_action_derivative φ q
  have hTu : T u=A u.1+B u.2 := congrArg (fun L : (D×F)→L[ℝ]F => L u) hT
  have hG : Form.eval₁ α (φ.action q.1 q.2) (A u.1)=Form.eval₁ α (φ.action q.1 z₀) (C u.1) :=
    (actual_normalized_group_orbit_covector φ α c hNorm hInv q.1 q.2 u.1).trans
      (actual_normalized_group_orbit_covector φ α c hNorm hInv q.1 z₀ u.1).symm
  let L : F→L[ℝ]ℝ := nativeOneCovector (α (φ.action q.1 q.2))
  have hL (v : F) : L v=Form.eval₁ α (φ.action q.1 q.2) v :=
    nativeOneCovector_eval (E:=F) (α (φ.action q.1 q.2)) v
  have hEvA : Form.eval₁ (Form.pullback a α : Form (D×F) (G×Z) 1) q u=
      Form.eval₁ α (φ.action q.1 q.2) (T u) := actual_native_form_eval₁_pullback a α q u
  have hEvM : Form.eval₁ (Form.pullback (E:=D×F) (Prod.fst : G×Z→G) m) q u=
      Form.eval₁ α (φ.action q.1 z₀) (C (P u)) :=
    (actual_native_form_eval₁_pullback (Prod.fst : G×Z→G) m q u).trans
      (actual_native_form_eval₁_pullback o₀ α q.1 (P u))
  have hEvQ : Form.eval₁ (Form.pullback (E:=D×F) (Prod.snd : G×Z→Z) α) q u=
      Form.eval₁ α q.2 (Q u) := actual_native_form_eval₁_pullback (Prod.snd : G×Z→Z) α q u
  rw [hEvA,hEvM,hEvQ,hTu,hP,hQ,←hL,map_add,hL,hL]
  exact congrArg₂ (·+·) hG (hInv q.1 q.2 u.2)

#print axioms actual_normalized_group_orbit_covector
#print axioms actual_normalized_group_joint_action_derivative
#print axioms actual_normalized_group_joint_action_pullback
end CannasHarness.Smooth.Ch30BookCircle
