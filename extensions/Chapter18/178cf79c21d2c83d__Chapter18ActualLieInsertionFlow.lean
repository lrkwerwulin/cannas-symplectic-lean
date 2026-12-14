import CannasHarness.Chapter18ActualLieInsertionJet
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum

/-! Actual Lie differentiation, using the original local flow's genuine pullback.
The native first time derivative of the spatial differential is the native
spatial differential of the first time derivative. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

noncomputable section
open ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff Topology

namespace CannasHarness.Ch18ActualLieInsertion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasDerivAt_pullbackAtId {n : ℕ}
    {a : ℝ → AlternatingForm E n} {D : ℝ → E →L[ℝ] E}
    {t : ℝ} {a' : AlternatingForm E n} {D' : E →L[ℝ] E}
    (ha : HasDerivAt a a' t) (hD : HasDerivAt D D' t)
    (hI : D t = .id ℝ E) :
    HasDerivAt (fun s => (a s).compContinuousLinearMap (D s))
      (a' + (a t).fderivCompContinuousLinearMap (.id ℝ E) D') t := by
  let W := ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ
  let em : AlternatingForm E n →L[ℝ] W :=
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
  let P := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n => E) (fun _ : Fin n => E) ℝ
  let z : Fin n → E →L[ℝ] E := fun _ => D t
  let z' : Fin n → E →L[ℝ] E := fun _ => D'
  have hpiF : HasFDerivAt (fun s : ℝ => fun _ : Fin n => D s)
      (ContinuousLinearMap.pi (fun _ : Fin n => ContinuousLinearMap.toSpanSingleton ℝ D')) t :=
    hasFDerivAt_pi.mpr (fun _ => hD.hasFDerivAt)
  have hpi : HasDerivAt (fun s : ℝ => fun _ : Fin n => D s) z' t := by
    refine hpiF.hasDerivAt.congr_deriv ?_
    funext i
    change (1:ℝ) • D' = D'
    exact one_smul ℝ D' 
  have hP := ContinuousMultilinearMap.hasFDerivAt (𝕜 := ℝ)
    (ι := Fin n) (E := fun _ : Fin n => E →L[ℝ] E) (F := W →L[ℝ] W) P z
  have hprep : HasDerivAt (fun s => P (fun _ : Fin n => D s))
      (P.linearDeriv z z') t :=
    HasFDerivAt.comp_hasDerivAt (l := ⇑P) (f := fun s : ℝ => fun _ : Fin n => D s) t hP hpi
  have ha0 : HasDerivAt (fun s => em (a s)) (em a') t :=
    (ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := AlternatingForm E n) (F := W) em
      (x := a t)).comp_hasDerivAt t ha
  let L := a' + (a t).fderivCompContinuousLinearMap (.id ℝ E) D'
  have hd : HasDerivAt (fun s => em ((a s).compContinuousLinearMap (D s))) (em L) t := by
    have hfun : (fun s => em ((a s).compContinuousLinearMap (D s))) =
        (fun s => P (fun _ : Fin n => D s) (em (a s))) := by
      funext s
      apply ContinuousMultilinearMap.ext
      intro v
      rfl
    rw [hfun]
    refine (hprep.clm_apply ha0).congr_deriv ?_
    apply ContinuousMultilinearMap.ext
    intro v
    change (P.linearDeriv z z' (a t).toContinuousMultilinearMap) v +
        (P z a'.toContinuousMultilinearMap) v =
      a' v + (a t).fderivCompContinuousLinearMap (.id ℝ E) D' v
    have hb : (P z a'.toContinuousMultilinearMap) v = a' v := by
      change a' (fun i => D t (v i)) = a' v
      rw [hI]
      rfl
    rw [hb, add_comm, ContinuousMultilinearMap.linearDeriv_apply, pullbackSlotDerivative_apply]
    apply congrArg (fun c : ℝ => a' v + c)
    simp only [_root_.sum_apply, ContinuousMultilinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (a t) (fun j => Function.update z i D' j (v j)) =
      (a t) (Function.update v i (D' (v i)))
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hj, z, hI]
  apply hasDerivAt_iff_hasFDerivAt.mpr
  apply HasFDerivAt.of_isLittleO
  have h := hd.hasFDerivAt.isLittleO
  rw [Asymptotics.isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [h (c := c) hc] with u hu
  change ‖(a u).compContinuousLinearMap (D u) - (a t).compContinuousLinearMap (D t) -
      (u-t) • L‖ ≤ c * ‖u-t‖
  change ‖em ((a u).compContinuousLinearMap (D u)) - em ((a t).compContinuousLinearMap (D t)) -
      (u-t) • em L‖ ≤ c * ‖u-t‖ at hu
  rw [← map_smul, ← map_sub, ← map_sub] at hu
  exact hu

private abbrev R (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousLinearMap.inl ℝ ℝ E
private abbrev H (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ContinuousLinearMap.inr ℝ ℝ E

def spatialDerivative (ρ : ℝ × E → E) (t : ℝ) (x : E) : E →L[ℝ] E :=
  fderiv ℝ (fun y => ρ (t,y)) x

def initialVelocity (ρ : ℝ × E → E) (x : E) : E :=
  fderiv ℝ ρ (0,x) (1,0)

private theorem spatial_eq {ρ : ℝ × E → E} {t : ℝ} {x : E}
    (h : DifferentiableAt ℝ ρ (t,x)) :
    spatialDerivative ρ t x = (fderiv ℝ ρ (t,x)).comp (H E) := by
  have hi : HasFDerivAt (fun y : E => (t,y)) (H E) x :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) t x
  exact (h.hasFDerivAt.comp x hi).fderiv

theorem hasDerivAt_timePoint {ρ : ℝ × E → E} {x : E}
    (h : DifferentiableAt ℝ ρ (0,x)) :
    HasDerivAt (fun t => ρ (t,x)) (initialVelocity ρ x) 0 := by
  have hi : HasDerivAt (fun t : ℝ => (t,x)) (1,0) 0 :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0:ℝ) x).hasDerivAt
  exact h.hasFDerivAt.comp_hasDerivAt 0 hi

theorem initialVelocity_differentiable {ρ : ℝ × E → E} {x : E}
    (hρ : ContDiffAt ℝ 2 ρ (0,x)) : DifferentiableAt ℝ (initialVelocity ρ) x := by
  have hJ := (hρ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  let L := ContinuousLinearMap.apply ℝ E ((1,0) : ℝ × E)
  exact L.differentiableAt.comp x (hJ.comp x ((H E).differentiableAt))

theorem hasDerivAt_spatialDerivative {ρ : ℝ × E → E} {x : E}
    (hρ : ContDiffAt ℝ 2 ρ (0,x)) :
    HasDerivAt (fun t => spatialDerivative ρ t x) (fderiv ℝ (initialVelocity ρ) x) 0 := by
  let J := fderiv ℝ ρ
  let DJ := fderiv ℝ J (0,x)
  let T : ((ℝ × E) →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E (1,0)
  let S : ((ℝ × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) E).flip (H E)
  have hJ := (hρ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have hi : HasDerivAt (fun t : ℝ => (t,x)) (1,0) 0 :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0:ℝ) x).hasDerivAt
  have hS : HasDerivAt (fun t : ℝ => S (J (t,x))) (S (DJ (1,0))) 0 :=
    S.hasFDerivAt.comp_hasDerivAt 0 (hJ.hasFDerivAt.comp_hasDerivAt 0 hi)
  have hX : HasFDerivAt (initialVelocity ρ) (T.comp (DJ.comp (H E))) x :=
    T.hasFDerivAt.comp x (hJ.hasFDerivAt.comp x (H E).hasFDerivAt)
  have hsym := hρ.isSymmSndFDerivAt (by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (le_refl (2 : ℕ∞ω)))
  have he : S (DJ (1,0)) = fderiv ℝ (initialVelocity ρ) x := by
    rw [hX.fderiv]
    ext u
    exact hsym (1,0) (0,u)
  apply (hS.congr_deriv he).congr_of_eventuallyEq
  have hev : ∀ᶠ p in 𝓝 (0,x), ContDiffAt ℝ 2 ρ p := hρ.eventually (by decide)
  have hv : ContinuousAt (fun t : ℝ => (t,x)) 0 := by fun_prop
  filter_upwards [hv.tendsto.eventually hev] with t ht
  exact spatial_eq (ht.differentiableAt (by decide))

def pullbackFamily {n : ℕ} (ρ : ℝ × E → E) (A : E → AlternatingForm E n)
    (x : E) (t : ℝ) : AlternatingForm E n :=
  (A (ρ (t,x))).compContinuousLinearMap (spatialDerivative ρ t x)

theorem hasDerivAt_actualPullback {n : ℕ} {ρ : ℝ × E → E} {A : E → AlternatingForm E n} {x : E}
    (hρ : ContDiffAt ℝ 2 ρ (0,x))
    (h0 : (fun y : E => ρ (0,y)) =ᶠ[𝓝 x] id)
    (hA : DifferentiableAt ℝ A x) :
    HasDerivAt (pullbackFamily ρ A x) (lieJet (initialVelocity ρ) A x) 0 := by
  have hx : ρ (0,x) = x := h0.eq_of_nhds
  have hd : spatialDerivative ρ 0 x = .id ℝ E := by
    unfold spatialDerivative
    rw [h0.fderiv_eq, fderiv_id]
  have ha := hA.hasFDerivAt
  have ha' : HasFDerivAt A (fderiv ℝ A x) (ρ (0,x)) := by rw [hx]; exact ha
  have hs := ha'.comp_hasDerivAt 0 (hasDerivAt_timePoint (hρ.differentiableAt (by decide)))
  have ht := hasDerivAt_pullbackAtId hs (hasDerivAt_spatialDerivative hρ) hd
  unfold pullbackFamily lieJet
  simpa only [Function.comp_apply, hx] using ht

def actualLie (ρ : ℝ × E → E) {n : ℕ} (A : E → AlternatingForm E n)
    (x : E) : AlternatingForm E n :=
  deriv (pullbackFamily ρ A x) 0

/-- Original §18.3 exercise in an arbitrary genuine open real coordinate
model, for all positive degrees. Lie differentiation is not supplied: it
is the actual time derivative of the actual spatial pullback. -/
theorem actual_lie_insert_commutator {n : ℕ} {ρ : ℝ × E → E} {Y : E → E}
    {A : E → AlternatingForm E (n+1)} {x : E}
    (hρ : ContDiffAt ℝ 2 ρ (0,x))
    (h0 : (fun y : E => ρ (0,y)) =ᶠ[𝓝 x] id)
    (hA : DifferentiableAt ℝ A x) (hY : DifferentiableAt ℝ Y x) :
    actualLie ρ (insertField Y A) x - (actualLie ρ A x).curryLeft (Y x) =
      (A x).curryLeft (VectorField.lieBracket ℝ (initialVelocity ρ) Y x) := by
  unfold actualLie
  rw [(hasDerivAt_actualPullback hρ h0 hA).deriv,
      (hasDerivAt_actualPullback hρ h0 (hasFDerivAt_insertField hA hY).differentiableAt).deriv]
  exact lieJet_insertion_commutator (initialVelocity ρ) Y A x hA hY

#print axioms initialVelocity_differentiable
#print axioms hasDerivAt_spatialDerivative
#print axioms hasDerivAt_actualPullback
#print axioms actual_lie_insert_commutator

end CannasHarness.Ch18ActualLieInsertion
