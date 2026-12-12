import CannasHarness.Chapter30ActualNormalizedGroupOrbitCovector

/-! Genuine native curvature horizontality follows by exterior
naturality on the actual joint action. On the mixed tangent pair
both pullbacks vanish separately: we do not assume the exterior
derivative of the arbitrary-dimensional group form vanishes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch27NativePullback

variable {D G F Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
local notation "IG" => 𝓘(ℝ,D)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,D×F)

local instance actualNormalizedGroupProductManifold : IsManifold IP ∞ (G×Z) := by
  have h : IsManifold (ModelWithCorners.prod IG IF) ∞ (G×Z) :=
    IsManifold.prod (I:=IG) (I':=IF) G Z
  rwa [modelWithCornersSelf_prod]

/-- Strong same-fibre horizontality for the genuine native curvature
of an invariant normalized form, in every original Lie direction. -/
theorem actual_normalized_group_curvature_annihilates_fundamental
    (φ : SmoothAction D G F Z) (α : Form F Z 1) (hα : α.IsSmooth) (c : D→L[ℝ]ℝ)
    (hNorm : ∀ z (X : D), Form.eval₁ α z (φ.fundamental X z)=c X)
    (hInv : ∀ g z (u : F),
      let L : F→L[ℝ]F := mfderiv IF IF (φ.action g) z
      Form.eval₁ α (φ.action g z) (L u)=Form.eval₁ α z u)
    (z : Z) (X : D) (v : F) :
    Form.eval₂ (Form.exteriorDerivative α) z (φ.fundamental X z) v=0 := by
  let a : G×Z→Z := fun q => φ.action q.1 q.2
  let o : G→Z := fun g => φ.action g z
  let m : Form D G 1 := Form.pullback o α
  let U : Form (D×F) (G×Z) 1 := Form.pullback (Prod.fst : G×Z→G) m
  let V : Form (D×F) (G×Z) 1 := Form.pullback (Prod.snd : G×Z→Z) α
  have ha : ContMDiff IP IF ∞ a := by rw [modelWithCornersSelf_prod]; exact φ.smooth
  have ho : ContMDiff IG IF ∞ o := φ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hfst : ContMDiff IP IG ∞ (Prod.fst : G×Z→G) := by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have hsnd : ContMDiff IP IF ∞ (Prod.snd : G×Z→Z) := by rw [modelWithCornersSelf_prod]; exact contMDiff_snd
  have hm : m.IsSmooth := native_pullback_smooth o ho α hα
  have hU : U.IsSmooth := native_pullback_smooth (Prod.fst : G×Z→G) hfst m hm
  have hV : V.IsSmooth := native_pullback_smooth (Prod.snd : G×Z→Z) hsnd α hα
  have hSplit : (Form.pullback a α : Form (D×F) (G×Z) 1)=U+V :=
    actual_normalized_group_joint_action_pullback φ α c hNorm hInv z
  have hUD : Form.exteriorDerivative U=
      Form.pullback (E:=D×F) (Prod.fst : G×Z→G) (Form.exteriorDerivative m) :=
    actual_native_form_exterior_pullback (Prod.fst : G×Z→G) hfst m hm
  have hVD : Form.exteriorDerivative V=
      Form.pullback (E:=D×F) (Prod.snd : G×Z→Z) (Form.exteriorDerivative α) :=
    actual_native_form_exterior_pullback (Prod.snd : G×Z→Z) hsnd α hα
  have hBasic : (Form.pullback a (Form.exteriorDerivative α) : Form (D×F) (G×Z) 2)=
      Form.pullback (E:=D×F) (Prod.fst : G×Z→G) (Form.exteriorDerivative m)+
      Form.pullback (E:=D×F) (Prod.snd : G×Z→Z) (Form.exteriorDerivative α) := by
    rw [←actual_native_form_exterior_pullback a ha α hα,hSplit,
      actual_native_form_exterior_add U V hU hV,hUD,hVD]
  let q : G×Z := (1,z)
  let L : (D×F)→L[ℝ]F := mfderiv IP IF a q
  let A : D→L[ℝ]F := mfderiv IG IF o 1
  let B : F→L[ℝ]F := mfderiv IF IF (φ.action 1) z
  let P : (D×F)→L[ℝ]D := mfderiv IP IG (Prod.fst : G×Z→G) q
  let Q : (D×F)→L[ℝ]F := mfderiv IP IF (Prod.snd : G×Z→Z) q
  have hB : B=ContinuousLinearMap.id ℝ F := by
    have h : φ.action (1:G)=id := funext φ.one
    exact (congrArg (fun f : Z→Z => (show F→L[ℝ]F from mfderiv IF IF f z)) h).trans mfderiv_id
  have hL : L=A.comp (ContinuousLinearMap.fst ℝ D F)+B.comp (ContinuousLinearMap.snd ℝ D F) :=
    actual_normalized_group_joint_action_derivative φ q
  have hL₁ : L (X,0)=φ.fundamental X z := by rw [hL]; change A X+B 0=A X; rw [map_zero,add_zero]
  have hL₂ : L (0,v)=v := by rw [hL,hB]; change A 0+v=v; rw [map_zero,zero_add]
  have hP : P=ContinuousLinearMap.fst ℝ D F := by dsimp [P]; rw [modelWithCornersSelf_prod]; exact mfderiv_fst
  have hQ : Q=ContinuousLinearMap.snd ℝ D F := by dsimp [Q]; rw [modelWithCornersSelf_prod]; exact mfderiv_snd
  have hE := congrArg (fun b : Form (D×F) (G×Z) 2 => Form.eval₂ b q (X,0) (0,v)) hBasic
  have hRe : Form.eval₂ (Form.exteriorDerivative α) (a q) (L (X,0)) (L (0,v))=
      Form.eval₂ (Form.exteriorDerivative m) (q.1) (P (X,0)) (P (0,v))+
      Form.eval₂ (Form.exteriorDerivative α) (q.2) (Q (X,0)) (Q (0,v)) := by
    change Form.eval₂ (Form.pullback a (Form.exteriorDerivative α) : Form (D×F) (G×Z) 2) q (X,0) (0,v)=
      Form.eval₂ (Form.pullback (E:=D×F) (Prod.fst : G×Z→G) (Form.exteriorDerivative m)) q (X,0) (0,v)+
      Form.eval₂ (Form.pullback (E:=D×F) (Prod.snd : G×Z→Z) (Form.exteriorDerivative α)) q (X,0) (0,v) at hE
    rw [actual_native_form_eval₂_pullback,actual_native_form_eval₂_pullback,actual_native_form_eval₂_pullback] at hE
    exact hE
  have haq : a q=z := φ.one z
  rw [haq,hL₁,hL₂,hP,hQ] at hRe
  have hleft : Form.eval₂ (Form.exteriorDerivative m) (1:G) X (0:D)=0 := by
    let W : D [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative m (1:G)
    change W ![X,0]=0
    rw [←nativePairContraction_eval,map_zero]
  have hright : Form.eval₂ (Form.exteriorDerivative α) z (0:F) v=0 := by
    let W : F [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α z
    change W ![(0:F),v]=0
    rw [←nativePairContraction_eval,map_zero,zero_apply]
  have hZ : Form.eval₂ (Form.exteriorDerivative m) (1:G) X (0:D) +
      Form.eval₂ (Form.exteriorDerivative α) z (0:F) v=0 := by rw [hleft,hright,zero_add]
  exact hRe.trans hZ

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Invariance of the actual exterior curvature follows by native
naturality applied to the actual invariant one-form. -/
theorem actual_normalized_group_curvature_invariant
    (φ : SmoothAction D G F Z) (α : Form F Z 1) (hα : α.IsSmooth)
    (hInv : ∀ g z (u : F),
      let L : F→L[ℝ]F := mfderiv IF IF (φ.action g) z
      Form.eval₁ α (φ.action g z) (L u)=Form.eval₁ α z u)
    (g : G) :
    Form.pullback (E:=F) (φ.action g) (Form.exteriorDerivative α)=Form.exteriorDerivative α := by
  have hS : ContMDiff IF IF ∞ (φ.action g) := φ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hA : (Form.pullback (E:=F) (φ.action g) α)=α := by
    funext z
    apply ContinuousAlternatingMap.ext
    intro vs
    let u : F := vs 0
    have hv : vs=![u] := by funext j; fin_cases j; rfl
    rw [hv]
    change Form.eval₁ (Form.pullback (E:=F) (φ.action g) α) z u=Form.eval₁ α z u
    rw [actual_native_form_eval₁_pullback]
    exact hInv g z u
  rw [←actual_native_form_exterior_pullback (φ.action g) hS α hα,hA]

#print axioms actual_normalized_group_curvature_annihilates_fundamental
#print axioms actual_normalized_group_curvature_invariant
end CannasHarness.Smooth.Ch30BookCircle
