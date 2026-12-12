import CannasHarness.Chapter28ActualNativeMarkedComplementProduct
import CannasHarness.Chapter28CompactFixedTangentAverage
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualTubeWholeOrbitDifferential
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeMarkedComplementProduct

variable {D Y E L X M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group L] [TopologicalSpace L] [ChartedSpace D L] [LieGroup 𝓘(ℝ,D) ∞ L]
  [TopologicalSpace X] [ChartedSpace Y X]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iˢ" => 𝓘(ℝ,Y)
local notation "Iᴾ" => (𝓘(ℝ,D).prod 𝓘(ℝ,Y))
local notation "Iᴹ" => 𝓘(ℝ,E)

omit [LieGroup 𝓘(ℝ,D) ∞ L] in
/-- Exact full native differential of the literal product tube at the
center, using only a genuine local diffeomorphism on its true open
source; no global differentiability of a chart extension is asserted. -/
theorem actualTubeDifferential_center
    (a : SmoothAction D L E M) (s : X→M) (z : X)
    (C : PartialDiffeomorph Iᴾ Iᴹ (L×X) M ∞)
    (hZ : ((1:L),z)∈C.source)
    (hC : ∀ q : L×X,C q=a.action q.1 (s q.2)) :
    (mfderiv Iᴾ Iᴹ (C : L×X→M) ((1:L),z) : (D×Y)→L[ℝ]E)=
      (mfderiv Iᴸ Iᴹ (fun l : L↦a.action l (s z)) (1:L) : D→L[ℝ]E).coprod
        (mfderiv Iˢ Iᴹ s z : Y→L[ℝ]E) := by
  let J : (D×Y)→L[ℝ]E := mfderiv Iᴾ Iᴹ (C : L×X→M) ((1:L),z)
  have hC' := (C.contMDiffOn_toFun.contMDiffAt (C.open_source.mem_nhds hZ)).mdifferentiableAt
    (by simp : (∞:ℕ∞ω)≠0)
  let l : L→L×X := fun l↦(l,z)
  let r : X→L×X := fun q↦(1,q)
  have hL : MDifferentiableAt Iᴸ Iᴾ l (1:L) :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have hR : MDifferentiableAt Iˢ Iᴾ r z :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hLC : (C:L×X→M) ∘ l=fun g : L↦a.action g (s z) := funext fun g↦hC (g,z)
  have hRC : (C:L×X→M) ∘ r=s := funext fun x↦(hC (1,x)).trans (a.one (s x))
  have h₁ (u : D) : (mfderiv Iᴸ Iᴹ (fun l : L↦a.action l (s z)) (1:L) : D→L[ℝ]E) u=J (u,0) := by
    have h := congrArg (fun A : D→L[ℝ]E↦A u) (mfderiv_comp (1:L) hC' hL)
    change (mfderiv Iᴸ Iᴹ ((C:L×X→M) ∘ l) (1:L) : D→L[ℝ]E) u=
      J ((mfderiv Iᴸ Iᴾ l (1:L) : D→L[ℝ](D×Y)) u) at h
    rwa [hLC,mfderiv_prod_left] at h
  have h₂ (v : Y) : (mfderiv Iˢ Iᴹ s z : Y→L[ℝ]E) v=J (0,v) := by
    have h := congrArg (fun A : Y→L[ℝ]E↦A v) (mfderiv_comp z hC' hR)
    change (mfderiv Iˢ Iᴹ ((C:L×X→M) ∘ r) z : Y→L[ℝ]E) v=
      J ((mfderiv Iˢ Iᴾ r z : Y→L[ℝ](D×Y)) v) at h
    rwa [hRC,mfderiv_prod_right] at h
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  let A : D→L[ℝ]E := mfderiv Iᴸ Iᴹ (fun l : L↦a.action l (s z)) (1:L)
  let B : Y→L[ℝ]E := mfderiv Iˢ Iᴹ s z
  change J (u,v)=A u+B v
  have ha : A u=J (u,0) := h₁ u
  have hb : B v=J (0,v) := h₂ v
  rw [ha,hb,←map_add]
  simp

/-- The true differential of literal left multiplication on the
product of the chosen original compact coordinate with the slice. -/
def actualTubeLeftJet (z : X) (l : L) : (D×Y)→L[ℝ](D×Y) :=
  mfderiv Iᴾ Iᴾ (fun q : L×X↦(l*q.1,q.2)) ((1:L),z)

/-- The actual native left-translation jet covers the whole tangent
fiber, by the true smooth global inverse of left multiplication. -/
def actualTubeLeftJetEquiv (z : X) (l : L) : (D×Y)≃L[ℝ](D×Y) :=
  (actualMarkedProductLeftTranslation (D:=D) (E:=Y) (L:=L) (X:=X) l).mfderivToContinuousLinearEquiv
    (by simp : (∞:ℕ∞ω)≠0) ((1:L),z)

theorem actualTubeLeftJetEquiv_value (z : X) (l : L) :
    (actualTubeLeftJetEquiv (D:=D) (Y:=Y) z l).toContinuousLinearMap=actualTubeLeftJet (D:=D) (Y:=Y) z l :=
  rfl

/-- Native covariance of the WHOLE ambient derivative, at every
point of the actual zero orbit. This uses the original actions and
actual smooth tube, not an asserted derivative frame. -/
theorem actualTubeDifferential_covariant
    (a : SmoothAction D L E M) (s : X→M) (z : X)
    (C : PartialDiffeomorph Iᴾ Iᴹ (L×X) M ∞)
    (hZ : ∀ l : L,(l,z)∈C.source)
    (hC : ∀ q : L×X,C q=a.action q.1 (s q.2)) (l : L) :
    (mfderiv Iᴾ Iᴹ (C : L×X→M) (l,z) : (D×Y)→L[ℝ]E).comp
      (actualTubeLeftJet (D:=D) (Y:=Y) z l)=
      (mfderiv Iᴹ Iᴹ (a.action l) (s z) : E→L[ℝ]E).comp
        (mfderiv Iᴾ Iᴹ (C : L×X→M) ((1:L),z) : (D×Y)→L[ℝ]E) := by
  let F : L×X→L×X := fun q↦(l*q.1,q.2)
  let A : M→M := a.action l
  have hF : ContMDiff Iᴾ Iᴾ ∞ F := (contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd
  have hA : ContMDiff Iᴹ Iᴹ ∞ A := a.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hC0 : C ((1:L),z)=s z := (hC ((1:L),z)).trans (a.one (s z))
  have hF0 : F ((1:L),z)=(l,z) := Prod.ext (mul_one _) rfl
  have hX : F ((1:L),z)∈C.source := hF0.symm ▸ hZ l
  have hD₁ := (C.contMDiffOn_toFun.contMDiffAt (C.open_source.mem_nhds hX)).mdifferentiableAt
    (by simp : (∞:ℕ∞ω)≠0)
  have hD₂ := (C.contMDiffOn_toFun.contMDiffAt (C.open_source.mem_nhds (hZ 1))).mdifferentiableAt
    (by simp : (∞:ℕ∞ω)≠0)
  have hEq : (C:L×X→M) ∘ F=A ∘ (C:L×X→M) := funext fun q↦
    (hC (F q)).trans ((a.mul l q.1 (s q.2)).trans (congrArg A (hC q).symm))
  have hLeft := mfderiv_comp ((1:L),z) hD₁ (hF.mdifferentiableAt (by simp))
  have hRight := mfderiv_comp ((1:L),z) (hA.mdifferentiableAt (by simp)) hD₂
  change (mfderiv Iᴾ Iᴹ ((C:L×X→M) ∘ F) ((1:L),z) : (D×Y)→L[ℝ]E)=
    (mfderiv Iᴾ Iᴹ (C : L×X→M) (F ((1:L),z)) : (D×Y)→L[ℝ]E).comp (actualTubeLeftJet (D:=D) (Y:=Y) z l) at hLeft
  change (mfderiv Iᴾ Iᴹ (A ∘ (C:L×X→M)) ((1:L),z) : (D×Y)→L[ℝ]E)=
    (mfderiv Iᴹ Iᴹ A (C ((1:L),z)) : E→L[ℝ]E).comp
      (mfderiv Iᴾ Iᴹ (C : L×X→M) ((1:L),z) : (D×Y)→L[ℝ]E) at hRight
  let d (f : L×X→M) : (D×Y)→L[ℝ]E := mfderiv Iᴾ Iᴹ f ((1:L),z)
  have hT : d ((C:L×X→M) ∘ F)=d (A ∘ (C:L×X→M)) := congrArg d hEq
  have h := hLeft.symm.trans (hT.trans hRight)
  rwa [hF0,hC0] at h

end CannasHarness.Chapter28ActualTubeWholeOrbitDifferential
