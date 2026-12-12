import CannasHarness.Chapter11ViterboActualSpectralCircleContinuity
import CannasHarness.Chapter11ViterboActualNativeFiniteDimensionalReduction

/-! Genuine continuous period-circle action on the original spectral
space, and genuine equivariance of the unique minimizing graph and
the actual C¹ reduced action. No equivariant minimax theorem is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualCircleEquivariantReduction
open Ch11ViterboActualNativePeriodicTimeShift Ch11ViterboActualNativeTimeShiftEquivariance
open Ch11ViterboActualSpectralCircleContinuity Ch11ViterboActualNativeFiniteDimensionalReduction
open Ch11ViterboPositiveSpectralSplit Ch11ViterboActualNativePositiveSpectralSplit
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualNativeComplementMinimizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def actualViterboCircleG (J : E→L[ℝ]E) (k T : ℝ) (hT : 0<T) (ε : ℝ) :
    Submodule ℝ (ActualViterboLpForcing E T) :=
  viterboPositiveSpectralSpace (actualViterboLpEndomorphism J k T hT.le) ε

def actualViterboCircleW (J : E→L[ℝ]E) (k T : ℝ) (hT : 0<T) (ε : ℝ) :
    Submodule ℝ (ActualViterboLpForcing E T) :=
  actualViterboLpSpectralComplement T (actualViterboCircleG J k T hT ε)

def actualViterboCircleActG (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) (ε : ℝ) (a : AddCircle T)
    (g : actualViterboCircleG J k T hT ε) : actualViterboCircleG J k T hT ε :=
  ⟨actualViterboNativeTimeShift T hT a g.val,
    (actual_viterbo_native_time_shift_preserves_spectral_summands J hJ k T hT hn a ε).1 g.val g.property⟩

def actualViterboCircleActW (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) (ε : ℝ) (a : AddCircle T)
    (w : actualViterboCircleW J k T hT ε) : actualViterboCircleW J k T hT ε :=
  ⟨actualViterboNativeTimeShift T hT a w.val,
    (actual_viterbo_native_time_shift_preserves_spectral_summands J hJ k T hT hn a ε).2 w.val w.property⟩

theorem actual_viterbo_circle_actG_laws_and_continuous
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) {ε : ℝ} (he : 0<ε) :
    let G := actualViterboCircleG J k T hT ε
    let S := actualViterboCircleActG J hJ k T hT hn ε
    (∀ g : G,S 0 g=g) ∧ (∀ a b : AddCircle T,∀ g : G,S (a+b) g=S a (S b g)) ∧
      Continuous (fun z : AddCircle T×G=>S z.1 z.2) := by
  refine ⟨?_,?_,?_⟩
  · intro g
    exact Subtype.ext (actual_viterbo_native_time_shift_zero T hT g.val)
  · intro a b g
    exact Subtype.ext (actual_viterbo_native_time_shift_add T hT a b g.val)
  · exact (actual_viterbo_positive_spectral_rotation_joint_continuous J hJ k T hT hn he).subtype_mk _

variable [FiniteDimensional ℝ E]

theorem actual_viterbo_native_reduced_fenchel_time_equivariant (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) {ε : ℝ} (he : 0<ε) (he' : ε<1/((k:ℝ)+(L:ℝ))) :
    let X := ActualViterboLpForcing E T
    let G := actualViterboCircleG J k T hT ε
    let W := actualViterboCircleW J k T hT ε
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H)
    let SG := actualViterboCircleActG J hJ k T hT hn ε
    let SW := actualViterboCircleActW J hJ k T hT hn ε
    ∃ m : G→W, let j : G→X := fun g=>(g:X)+(m g:X)
      let Φ : G→ℝ := Ψ∘j
      ContDiff ℝ 1 Φ ∧ (∀g : G,fderiv ℝ Φ g=0 ↔ fderiv ℝ Ψ (j g)=0) ∧
      ∀ a : AddCircle T,∀g : G,m (SG a g)=SW a (m g) ∧ Φ (SG a g)=Φ g := by
  let X := ActualViterboLpForcing E T
  let G := actualViterboCircleG J k T hT ε
  let W := actualViterboCircleW J k T hT ε
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H)
  let S := actualViterboNativeTimeShift (E:=E) T hT
  let SG := actualViterboCircleActG J hJ k T hT hn ε
  let SW := actualViterboCircleActW J hJ k T hT hn ε
  let c := actualViterboComplementModulus k L ε
  have hc : 0<c := actual_viterbo_complement_modulus_pos he'
  obtain ⟨_,m₀,_,hC1,hGap,_,hCrit,_⟩ := actual_viterbo_native_fenchel_finite_dimensional_reduction
    J hJ hJi hBk T hT.le hn H p hH hL he he'
  let m : G→W := m₀
  have hC : Continuous (actualViterboFenchelDual k H) :=
    continuous_iff_continuousAt.mpr fun v=>(actual_viterbo_fenchel_dual_hasFDerivAt hBk H p hH hL v).continuousAt
  have hI (a : AddCircle T) (u : X) : Ψ (S a u)=Ψ u :=
    actual_viterbo_native_time_shift_preserves_action J hJ k T hT hn a _ hC u
  have hM (g : G) (v : W) : Ψ ((g:X)+(m g:X))+c*‖v-m g‖^2≤Ψ ((g:X)+(v:X)) := hGap g v
  refine ⟨m,hC1,hCrit,?_⟩
  intro a g
  let z := SG a g
  let w := SW a (m g)
  let v := SW (-a) (m z)
  have hv : S a (v:X)=(m z:X) := by
    change S a (S (-a) (m z:X))=(m z:X)
    dsimp [S]
    rw [←actual_viterbo_native_time_shift_add,add_neg_cancel,actual_viterbo_native_time_shift_zero]
  have h₁ := hM z w
  have h₂ := hM g v
  have hzw : Ψ ((z:X)+(w:X))=Ψ ((g:X)+(m g:X)) := by
    change Ψ (S a (g:X)+S a (m g:X))=_
    rw [←map_add,hI]
  have hgv : Ψ ((g:X)+(v:X))=Ψ ((z:X)+(m z:X)) := by
    rw [←hI a ((g:X)+(v:X)),map_add,hv]
    rfl
  rw [hzw] at h₁
  rw [hgv] at h₂
  have hQ : c*‖w-m z‖^2≤0 := by
    linarith only [h₁,h₂,mul_nonneg hc.le (sq_nonneg ‖v-m g‖)]
  have heq : m z=w := by
    by_contra hn'
    have hpos : 0<c*‖w-m z‖^2 :=
      mul_pos hc (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h=>hn' h.symm))) 2)
    exact (not_lt_of_ge hQ) hpos
  refine ⟨heq,?_⟩
  change Ψ ((z:X)+(m z:X))=Ψ ((g:X)+(m g:X))
  rw [heq]
  exact hzw

#print axioms actual_viterbo_circle_actG_laws_and_continuous
#print axioms actual_viterbo_native_reduced_fenchel_time_equivariant
end CannasHarness.Smooth.Ch11ViterboActualCircleEquivariantReduction
