import CannasHarness.Chapter30ActualCircleConnectionActionPullback

/-! Genuine abelian curvature horizontality by joint action
naturality. The normalized connection pulls back to base plus
a one-dimensional group covector. Its exterior derivative on the
group is zero by actual alternation, so the actual mixed tangent
gives contraction of dα with the original fundamental vector zero. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch16LocalExteriorCalculus Ch27NativePullback

section Exterior
variable {D H X M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ,D) ∞ X]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold 𝓘(ℝ,H) ∞ M]

theorem actual_native_form_exterior_pullback {k : ℕ}
    (f : X→M) (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,H) ∞ f)
    (α : Form H M k) (hα : α.IsSmooth) :
    Form.exteriorDerivative (Form.pullback f α : Form D X k) =
      Form.pullback f (Form.exteriorDerivative α) := by
  funext p
  exact exteriorDerivative_pullback_onOpen f isOpen_univ hf.contMDiffOn α hα p (mem_univ p)

omit [IsManifold 𝓘(ℝ,H) ∞ M] in
theorem actual_native_form_exterior_add {k : ℕ}
    (A B : Form H M k) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    Form.exteriorDerivative (A+B)=Form.exteriorDerivative A+Form.exteriorDerivative B := by
  funext p
  let c := chartAt H p
  let y := c p
  let L : H→L[ℝ] H := mfderiv 𝓘(ℝ,H) 𝓘(ℝ,H) c p
  have hy : y∈c.target := c.map_source (mem_chart_source H p)
  have ht := c.open_target.uniqueDiffOn (𝕜:=ℝ) y hy
  have he : Form.inChart (A+B) p=Form.inChart A p+Form.inChart B p := by
    funext x
    ext v
    rfl
  change (extDerivWithin (Form.inChart (A+B) p) c.target y).compContinuousLinearMap L=
    (extDerivWithin (Form.inChart A p) c.target y).compContinuousLinearMap L+
      (extDerivWithin (Form.inChart B p) c.target y).compContinuousLinearMap L
  rw [he,extDerivWithin_add ht ((hA p y hy).differentiableWithinAt (by simp))
    ((hB p y hy).differentiableWithinAt (by simp))]
  rfl

omit [IsManifold 𝓘(ℝ,D) ∞ X] [IsManifold 𝓘(ℝ,H) ∞ M] in
theorem actual_native_form_eval₂_pullback
    (f : X→M) (α : Form H M 2) (p : X) (u v : D) :
    Form.eval₂ (Form.pullback f α : Form D X 2) p u v =
      Form.eval₂ α (f p) ((show D→L[ℝ] H from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,H) f p) u)
        ((show D→L[ℝ] H from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,H) f p) v) := by
  let L : D→L[ℝ] H := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,H) f p
  change α (f p) (fun j => L (![u,v] j))=α (f p) ![L u,L v]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Genuine alternating degree-two tensor on the real line vanishes. -/
theorem actual_real_line_two_tensor_zero (Ω : ℝ [⋀^Fin 2]→L[ℝ] ℝ) : Ω=0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  change Ω v=0
  rw [hv,← nativePairContraction_eval]
  let C := nativePairContraction Ω
  have h0 : C 1 1=0 := nativePairContraction_self Ω 1
  change C (v 0) (v 1)=0
  calc
    C (v 0) (v 1)=C (v 0 • (1:ℝ)) (v 1 • (1:ℝ)) := by simp
    _=0 := by simp only [map_smul,smul_apply,h0,smul_zero]
end Exterior

variable {G F Z : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,ℝ×F)

local instance (priority := 10) nativeCurvatureProductChartedSpace : ChartedSpace (ℝ×F) (G×Z) :=
  prodChartedSpace ℝ G F Z
local instance nativeCurvatureProductManifold : IsManifold IP ∞ (G×Z) := by
  have h : IsManifold (ModelWithCorners.prod IR IF) ∞ (G×Z) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- The exterior curvature of the genuine smooth normalized
invariant connection annihilates the original fundamental
vector of every real Lie direction. No horizontal-curvature
condition or Cartan identity is supplied. -/
theorem actual_circle_curvature_annihilates_fundamental
    (φ : SmoothAction ℝ G F Z) (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z : Z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v)
    (z : Z) (X : ℝ) (v : F) :
    Form.eval₂ (Form.exteriorDerivative α) z (φ.fundamental X z) v=0 := by
  let a : G×Z→Z := fun q => φ.action q.1 q.2
  let o : G→Z := fun g => φ.action g z
  let m : Form ℝ G 1 := Form.pullback o α
  let U : Form (ℝ×F) (G×Z) 1 := Form.pullback (Prod.fst : G×Z→G) m
  let V : Form (ℝ×F) (G×Z) 1 := Form.pullback (Prod.snd : G×Z→Z) α
  have ha : ContMDiff IP IF ∞ a := by rw [modelWithCornersSelf_prod]; exact φ.smooth
  have ho : ContMDiff IR IF ∞ o := φ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hfst : ContMDiff IP IR ∞ (Prod.fst : G×Z→G) :=
    by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have hsnd : ContMDiff IP IF ∞ (Prod.snd : G×Z→Z) :=
    by rw [modelWithCornersSelf_prod]; exact contMDiff_snd
  have hm : m.IsSmooth := native_pullback_smooth o ho α hα
  have hU : U.IsSmooth := native_pullback_smooth (Prod.fst : G×Z→G) hfst m hm
  have hV : V.IsSmooth := native_pullback_smooth (Prod.snd : G×Z→Z) hsnd α hα
  have hSplit : (Form.pullback a α : Form (ℝ×F) (G×Z) 1)=U+V :=
    actual_circle_connection_joint_action_pullback φ α hNorm hInv z
  have hU0 : Form.exteriorDerivative U=0 := by
    change Form.exteriorDerivative (Form.pullback (Prod.fst : G×Z→G) m : Form (ℝ×F) (G×Z) 1)=0
    rw [actual_native_form_exterior_pullback (Prod.fst : G×Z→G) hfst m hm]
    have hd : Form.exteriorDerivative m=0 := funext fun p => actual_real_line_two_tensor_zero _
    rw [hd]
    funext p
    ext t
    rfl
  have hVD : Form.exteriorDerivative V =
      Form.pullback (Prod.snd : G×Z→Z) (Form.exteriorDerivative α) :=
    actual_native_form_exterior_pullback (Prod.snd : G×Z→Z) hsnd α hα
  have hBasic :
      (Form.pullback a (Form.exteriorDerivative α) : Form (ℝ×F) (G×Z) 2)=
      Form.pullback (Prod.snd : G×Z→Z) (Form.exteriorDerivative α) := by
    rw [← actual_native_form_exterior_pullback a ha α hα,hSplit,
      actual_native_form_exterior_add U V hU hV,hU0,zero_add,hVD]
  let q : G×Z := (1,z)
  let D : (ℝ×F)→L[ℝ] F := mfderiv IP IF a q
  let A : ℝ→L[ℝ] F := mfderiv IR IF o 1
  let B : F→L[ℝ] F := mfderiv IF IF (φ.action 1) z
  let S : (ℝ×F)→L[ℝ] F := mfderiv IP IF (Prod.snd : G×Z→Z) q
  have hB : B=ContinuousLinearMap.id ℝ F := by
    have h : φ.action (1:G)=id := funext φ.one
    exact (congrArg (fun f : Z→Z => (show F→L[ℝ] F from mfderiv IF IF f z)) h).trans mfderiv_id
  have hD : D=A.comp (ContinuousLinearMap.fst ℝ ℝ F)+B.comp (ContinuousLinearMap.snd ℝ ℝ F) :=
    actualJointCircleAction_partial_derivatives φ q
  have hD₁ : D (X,0)=φ.fundamental X z := by
    rw [hD]
    change A X+B 0=A X
    rw [map_zero,add_zero]
  have hD₂ : D (0,v)=v := by
    rw [hD,hB]
    change A 0+v=v
    rw [map_zero,zero_add]
  have hS : S=ContinuousLinearMap.snd ℝ ℝ F := by
    dsimp [S]
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  have hE := congrArg (fun η : Form (ℝ×F) (G×Z) 2 =>
    Form.eval₂ η q (X,0) (0,v)) hBasic
  rw [actual_native_form_eval₂_pullback,actual_native_form_eval₂_pullback] at hE
  change Form.eval₂ (Form.exteriorDerivative α) (a q) (D (X,0)) (D (0,v)) =
    Form.eval₂ (Form.exteriorDerivative α) z (S (X,0)) (S (0,v)) at hE
  have hqA : a q=z := φ.one z
  rw [hD₁,hD₂,hS,hqA] at hE
  have hz : Form.eval₂ (Form.exteriorDerivative α) z (0:F) v=0 := by
    let Ω : F [⋀^Fin 2]→L[ℝ] ℝ := Form.exteriorDerivative α z
    change Ω ![(0:F),v]=0
    rw [← nativePairContraction_eval Ω,map_zero,zero_apply]
  exact hE.trans hz

#print axioms actual_native_form_exterior_pullback
#print axioms actual_native_form_exterior_add
#print axioms actual_native_form_eval₂_pullback
#print axioms actual_real_line_two_tensor_zero
#print axioms actual_circle_curvature_annihilates_fundamental
end CannasHarness.Smooth.Ch30ActualCircleCoupling
