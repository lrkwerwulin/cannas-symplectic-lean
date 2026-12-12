import CannasHarness.Chapter26ActualHW20NativeCPGlobalSymplectic
import CannasHarness.CodexAIGCMomentMaps

/-! Descent of the actual complex-linear group action to the original native
projectivization. Smoothness and both tangent rules use the actual original
projection, not a supplied projective action or supplied tangent convention. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousAlternatingMap
open scoped Manifold ContDiff InnerProductSpace
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch21HW16 Ch26HW20Hopf
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "E" => EuclideanSpace ℂ N
local notation "P" => HW20NativeCP n
local notation "F" => HW20CPModel n
local notation "IP" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)

theorem hw20CPProjection_exists_nonzero (p : P) :
    ∃ z : E, z ≠ 0 ∧ hw20CPProjection n z = p := by
  obtain ⟨i, hi⟩ := hw20CP_pivot_exists p
  exact ⟨hw20CPLocalSection i 1 p, hw20CPLocalSection_ne_zero i 1 one_ne_zero p,
    hw20CPLocalSection_right i 1 one_ne_zero p hi⟩

theorem hw20CPProjection_eq_iff_scale (z w : E) (hz : z ≠ 0) (hw : w ≠ 0) :
    hw20CPProjection n z = hw20CPProjection n w ↔ ∃ a : ℂ, a ≠ 0 ∧ a • w = z := by
  constructor
  · intro h
    rw [hw20CPProjection_nonzero z hz, hw20CPProjection_nonzero w hw] at h
    unfold hw20CPRay at h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
    have he : a • w = z := (hw20CPRawEquiv n).injective
      ((map_smul (hw20CPRawEquiv n) a w).trans ha)
    exact ⟨a, fun h => hz (by simpa [h] using he.symm), he⟩
  · rintro ⟨a, ha, rfl⟩
    rw [hw20CPProjection_nonzero _ hz, hw20CPProjection_nonzero _ hw, hw20CPRay_smul a ha w hw]

/-- A jointly smooth actual representation on the homogeneous vector space. -/
structure HW20ComplexLinearLift (n : ℕ) (D G : Type*)
    [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace G] [ChartedSpace D G] where
  linear : G → EuclideanSpace ℂ (Fin (n+1)) →L[ℂ] EuclideanSpace ℂ (Fin (n+1))
  one : ∀ z, linear 1 z = z
  mul : ∀ g h z, linear (g*h) z = linear g (linear h z)
  smooth : ContMDiff (𝓘(ℝ,D).prod 𝓘(ℝ,EuclideanSpace ℂ (Fin (n+1))))
    𝓘(ℝ,EuclideanSpace ℂ (Fin (n+1))) ∞ (fun p : G × EuclideanSpace ℂ (Fin (n+1)) =>
      linear p.1 p.2)

variable {D G : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
local notation "IG" => 𝓘(ℝ,D)
variable (L : HW20ComplexLinearLift n D G)

theorem HW20ComplexLinearLift.nonzero (g : G) (z : E) (hz : z ≠ 0) : L.linear g z ≠ 0 := by
  intro h
  apply hz
  calc
    z = L.linear (g⁻¹ * g) z := by rw [inv_mul_cancel, L.one]
    _ = L.linear g⁻¹ (L.linear g z) := L.mul _ _ _
    _ = 0 := by rw [h, _root_.map_zero]

def HW20ComplexLinearLift.homogeneousAction : SmoothAction D G E E where
  action g z := L.linear g z
  one := L.one
  mul := L.mul
  smooth := L.smooth

def hw20CPSelectedRep (p : P) : E := hw20CPLocalSection (hw20CPChosenPivot p) 1 p

theorem hw20CPSelectedRep_nonzero (p : P) : hw20CPSelectedRep p ≠ 0 :=
  hw20CPLocalSection_ne_zero _ 1 one_ne_zero p

theorem hw20CPSelectedRep_projection (p : P) : hw20CPProjection n (hw20CPSelectedRep p) = p :=
  hw20CPLocalSection_right _ 1 one_ne_zero p (hw20CPChosenPivot_mem p)

def HW20ComplexLinearLift.projectiveMap (g : G) (p : P) : P :=
  hw20CPProjection n (L.linear g (hw20CPSelectedRep p))

/-- The operation really sends each ray [z] to [g z], on every representative. -/
theorem HW20ComplexLinearLift.projectiveMap_projection (g : G) (z : E) (hz : z ≠ 0) :
    L.projectiveMap g (hw20CPProjection n z) = hw20CPProjection n (L.linear g z) := by
  let p := hw20CPProjection n z
  obtain ⟨a, ha, he⟩ := (hw20CPProjection_eq_iff_scale (hw20CPSelectedRep p) z
    (hw20CPSelectedRep_nonzero p) hz).mp (hw20CPSelectedRep_projection p)
  unfold HW20ComplexLinearLift.projectiveMap
  change hw20CPProjection n (L.linear g (hw20CPSelectedRep p)) = _
  rw [← he, map_smul]
  exact (hw20CPProjection_eq_iff_scale _ _ (smul_ne_zero ha (L.nonzero g z hz))
    (L.nonzero g z hz)).mpr ⟨a, ha, rfl⟩

theorem HW20ComplexLinearLift.projectiveMap_smooth :
    ContMDiff (ModelWithCorners.prod IG IP) IP ∞ (fun gp : G × P => L.projectiveMap gp.1 gp.2) := by
  rintro ⟨g,p⟩
  obtain ⟨i, hi⟩ := hw20CP_pivot_exists p
  let s := hw20CPLocalSection i 1
  have hs0 : ContMDiffAt (ModelWithCorners.prod IG IP) IP ∞ (@Prod.snd G P) (g,p) :=
    contMDiffAt_snd
  have hs : ContMDiffAt (ModelWithCorners.prod IG IP) IE ∞ (s ∘ (@Prod.snd G P)) (g,p) :=
    (hw20CPLocalSection_contMDiffAt i 1 p hi).comp (g,p) hs0
  have hv : ContMDiffAt (ModelWithCorners.prod IG IP) IE ∞
      (fun gp : G × P => L.linear gp.1 (s gp.2)) (g,p) :=
    L.smooth.contMDiffAt.comp _ (contMDiffAt_fst.prodMk hs)
  have hn : ∀ q : P, s q ≠ 0 := hw20CPLocalSection_ne_zero i 1 one_ne_zero
  have h := (hw20CPProjection_contMDiffAt _ (L.nonzero g (s p) (hn p))).comp (g,p) hv
  apply h.congr_of_eventuallyEq
  have ho : IsOpen {gp : G × P | gp.2 ∈ (hw20CPAffine i).source} :=
    (hw20CPAffine i).open_source.preimage continuous_snd
  filter_upwards [ho.mem_nhds hi] with gp hgp
  change L.projectiveMap gp.1 gp.2 = hw20CPProjection n (L.linear gp.1 (s gp.2))
  exact (congrArg (L.projectiveMap gp.1)
    (hw20CPLocalSection_right i 1 one_ne_zero gp.2 hgp)).symm.trans
      (L.projectiveMap_projection gp.1 _ (hn gp.2))

def HW20ComplexLinearLift.projectiveAction : SmoothAction D G F P where
  action := L.projectiveMap
  one p := by
    obtain ⟨z, hz, rfl⟩ := hw20CPProjection_exists_nonzero p
    rw [L.projectiveMap_projection 1 z hz, L.one]
  mul g h p := by
    obtain ⟨z, hz, rfl⟩ := hw20CPProjection_exists_nonzero p
    rw [L.projectiveMap_projection (g*h) z hz, L.projectiveMap_projection h z hz,
      L.projectiveMap_projection g _ (L.nonzero h z hz), L.mul]
  smooth := L.projectiveMap_smooth

theorem HW20ComplexLinearLift.projectiveAction_contMDiff (g : G) :
    ContMDiff IP IP ∞ (L.projectiveAction.action g) :=
  L.projectiveAction.smooth.comp (contMDiff_const.prodMk contMDiff_id)

theorem HW20ComplexLinearLift.projectiveAction_spatialDerivative (g : G) (z : E) (hz : z ≠ 0) :
    (show F →L[ℝ] F from mfderiv IP IP (L.projectiveAction.action g)
      (hw20CPProjection n z)).comp (mfderiv IE IP (hw20CPProjection n) z) =
    (show E →L[ℝ] F from mfderiv IE IP (hw20CPProjection n) (L.linear g z)).comp
      ((L.linear g).restrictScalars ℝ) := by
  let pr := hw20CPProjection n
  let C := (L.linear g).restrictScalars ℝ
  let f := L.projectiveAction.action g
  have hf := (L.projectiveAction_contMDiff g).mdifferentiableAt (x := pr z) (by simp)
  have hZ := (hw20CPProjection_contMDiffAt z hz).mdifferentiableAt (by simp)
  have he := (hw20CPProjection_contMDiffAt (L.linear g z) (L.nonzero g z hz)).mdifferentiableAt (by simp)
  have hEq : (f ∘ pr) =ᶠ[𝓝 z] pr ∘ C := by
    apply Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hz)
    intro w hw
    exact L.projectiveMap_projection g w hw
  calc
    _ = mfderiv IE IP (f ∘ pr) z := (mfderiv_comp z hf hZ).symm
    _ = mfderiv IE IP (pr ∘ C) z := hEq.mfderiv_eq
    _ = _ := (he.hasMFDerivAt.comp z C.hasFDerivAt.hasMFDerivAt).mfderiv

theorem HW20ComplexLinearLift.projectiveAction_fundamental (X : D) (z : E) (hz : z ≠ 0) :
    L.projectiveAction.fundamental X (hw20CPProjection n z) =
      (mfderiv IE IP (hw20CPProjection n) z : E →L[ℝ] F)
        (L.homogeneousAction.fundamental X z) := by
  let pr := hw20CPProjection n
  let O : G → E := fun g => L.linear g z
  have hO : ContMDiff IG IE ∞ O := L.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have h1 : O 1 = z := L.one z
  have hp : MDifferentiableAt IE IP pr (O 1) := by
    rw [h1]
    exact (hw20CPProjection_contMDiffAt z hz).mdifferentiableAt (by simp)
  have heq : (fun g : G => L.projectiveAction.action g (pr z)) = pr ∘ O :=
    funext (fun g => L.projectiveMap_projection g z hz)
  change mfderiv IG IP (fun g : G => L.projectiveAction.action g (pr z)) 1 X =
    (mfderiv IE IP pr z : E →L[ℝ] F) (mfderiv IG IE O 1 X)
  rw [heq, mfderiv_comp _ hp (hO.mdifferentiableAt (by simp)), h1]
  rfl

theorem hw20NativeCPFS_pair_on_projection (z u v : E) (hz : z ≠ 0) :
    Form.eval₂ (hw20OriginalFubiniStudy n).form (hw20CPProjection n z)
      (mfderiv IE IP (hw20CPProjection n) z u) (mfderiv IE IP (hw20CPProjection n) z v) =
      (homogeneousKernel z u v).im := by
  have h := congrArg (fun T : E [⋀^Fin 2]→L[ℝ] ℝ => T ![u,v])
    (hw20NativeCPFS_homogeneous_pullback z hz)
  let D : E →L[ℝ] F := mfderiv IE IP (hw20CPProjection n) z
  have hv : D ∘ ![u,v] = ![D u,D v] := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg (hw20NativeCPFS n (hw20CPProjection n z)) hv).symm.trans
    (h.trans (hw20HomogeneousRealFS_eval z u v hz))

theorem HW20ComplexLinearLift.projectiveAction_preservesFS
    (hLin : ∀ (g : G) (u v : E), inner ℂ (L.linear g u) (L.linear g v) = inner ℂ u v) :
    L.projectiveAction.IsSymplectic (hw20OriginalFubiniStudy n) := by
  intro g
  funext p
  obtain ⟨z, hz, rfl⟩ := hw20CPProjection_exists_nonzero p
  let pr := hw20CPProjection n
  let p := pr z
  let f := L.projectiveAction.action g
  let W := (hw20OriginalFubiniStudy n).form
  let Dp : E →L[ℝ] F := mfderiv IE IP pr z
  let C := L.linear g
  have hq : f p = pr (C z) := L.projectiveMap_projection g z hz
  have hD (u : E) : (mfderiv IP IP f p : F →L[ℝ] F) (Dp u) =
      (mfderiv IE IP pr (C z) : E →L[ℝ] F) (C u) :=
    congrArg (fun K : E →L[ℝ] F => K u) (L.projectiveAction_spatialDerivative g z hz)
  have hsq : bookSquareNorm (C z) = bookSquareNorm z := by
    simp only [bookSquareNorm,InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    rw [hLin]
  have hK (u v : E) : homogeneousKernel (C z) (C u) (C v) = homogeneousKernel z u v := by
    simp only [homogeneousKernel, hsq, show ∀ x y : E, inner ℂ (C x) (C y) = inner ℂ x y
      from hLin g]
  apply ContinuousAlternatingMap.ext
  intro vs
  have hsurj : Surjective Dp := hw20CPProjection_mfderiv_surjective z hz
  obtain ⟨u, hu⟩ := hsurj (vs 0)
  obtain ⟨v, hv⟩ := hsurj (vs 1)
  have hvp : ![Dp u, Dp v] = vs := by
    funext i
    fin_cases i
    · exact hu
    · exact hv
  rw [← hvp]
  have hpair : (show Fin 2 → F from (mfderiv IP IP f p : F →L[ℝ] F) ∘ ![Dp u,Dp v]) =
      ![(mfderiv IE IP pr (C z) : E →L[ℝ] F) (C u),
        (mfderiv IE IP pr (C z) : E →L[ℝ] F) (C v)] := by
    funext i
    fin_cases i
    · exact hD u
    · exact hD v
  change W (f p) ((mfderiv IP IP f p : F →L[ℝ] F) ∘ ![Dp u,Dp v]) = W p ![Dp u,Dp v]
  let H : Fin 2 → F := ![(mfderiv IE IP pr (C z) : E →L[ℝ] F) (C u),
    (mfderiv IE IP pr (C z) : E →L[ℝ] F) (C v)]
  exact (congrArg (fun t : Fin 2 → F => W (f p) t) hpair).trans
    ((congrArg (fun q : P => W q H) hq).trans
      ((hw20NativeCPFS_pair_on_projection (C z) (C u) (C v) (L.nonzero g z hz)).trans
        ((congrArg Complex.im (hK u v)).trans (hw20NativeCPFS_pair_on_projection z u v hz).symm)))

#print axioms hw20CPProjection_exists_nonzero
#print axioms hw20CPProjection_eq_iff_scale
#print axioms HW20ComplexLinearLift.projectiveAction
#print axioms HW20ComplexLinearLift.projectiveAction_spatialDerivative
#print axioms HW20ComplexLinearLift.projectiveAction_fundamental
#print axioms HW20ComplexLinearLift.projectiveAction_preservesFS
end CannasHarness.Smooth.Ch26HW20NativeCP
