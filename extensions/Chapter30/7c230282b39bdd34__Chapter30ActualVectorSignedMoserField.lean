import CannasHarness.Chapter30ActualVectorCouplingRelativeDifference
import CannasHarness.Chapter30ActualNativeInversePencilSection

/-! The true native signed inverse-contraction field preserves the
whole vector moment. This is not a supplied integrability or flow
claim. Orientation here is sigma at zero, Omega at one. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling

variable {I F Z : Type*} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  {r : ℝ}
local notation "Y" => I→ℝ
local notation "VA" => actualNativeVectorDomainBall Y r
local notation "N" => Z×VA
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IH
local notation "Alt2" => ((F×Y) [⋀^Fin 2]→L[ℝ]ℝ)

theorem actual_native_vector_signed_pencil_field_horizontal
    (σ Ω : Form (F×Y) N 2) (P : Form (F×Y) N 1)
    (s : ℝ) (p : N) (J : I→F)
    (hND : actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine σ Ω s p))
    (hHam : ∀ i (v : F×Y), Form.eval₂ σ p (J i,0) v=v.2 i ∧ Form.eval₂ Ω p (J i,0) v=v.2 i)
    (hP : ∀ i, Form.eval₁ P p (J i,0)=0) :
    let X : F×Y := actualNativeSignedPencilField σ Ω P s p
    X.2=0 ∧ Form.eval₁ P p X=0 := by
  let X : F×Y := actualNativeSignedPencilField σ Ω P s p
  let C : Alt2 := actualNativeCouplingAffine σ Ω s p
  have hNeg (v : F×Y) : C ![X,v]= -Form.eval₁ P p v :=
    actual_native_signed_pencil_contraction σ Ω P s p hND v
  have hPa : Form.eval₁ P p X=0 := by
    have h := nativePairContraction_self C X
    rw [nativePairContraction_eval,hNeg,neg_eq_zero] at h
    exact h
  refine ⟨funext fun i => ?_,hPa⟩
  let v : F×Y := (J i,0)
  have hV : C ![v,X]=X.2 i := by
    change (1-s)*Form.eval₂ σ p (J i,0) X+s*Form.eval₂ Ω p (J i,0) X=X.2 i
    rw [(hHam i X).1,(hHam i X).2]
    ring
  have hZ : C ![X,v]=0 := by rw [hNeg]; exact neg_eq_zero.mpr (hP i)
  have hSkew := nativePairContraction_swap C v X
  rw [nativePairContraction_eval,nativePairContraction_eval,hV,hZ,neg_zero] at hSkew
  exact hSkew

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]

omit [FiniteDimensional ℝ F] in
theorem actual_native_vector_clock_action_jet_surjective
    (φ : SmoothAction D G F Z) (g : G) (p : N) :
    Surjective (show (F×Y)→L[ℝ](F×Y) from mfderiv IH IH (actualConstantClockAction (A:=VA) φ g) p) := by
  let a : N→N := actualConstantClockAction φ g
  let b : N→N := actualConstantClockAction φ g⁻¹
  have ha : ContMDiff IH IH ∞ a := actual_constant_clock_action_contMDiff φ g
  have hb : ContMDiff IH IH ∞ b := actual_constant_clock_action_contMDiff φ g⁻¹
  have hab : a ∘ b=id := by
    funext x
    apply Prod.ext
    · change φ.action g (φ.action g⁻¹ x.1)=x.1
      rw [←φ.mul,mul_inv_cancel,φ.one]
    · rfl
  have hba : b (a p)=p := by
    apply Prod.ext
    · change φ.action g⁻¹ (φ.action g p.1)=p.1
      rw [←φ.mul,inv_mul_cancel,φ.one]
    · rfl
  let L : (F×Y)→L[ℝ](F×Y) := mfderiv IH IH a p
  let L' : (F×Y)→L[ℝ](F×Y) := mfderiv IH IH a (b (a p))
  let M : (F×Y)→L[ℝ](F×Y) := mfderiv IH IH b (a p)
  let K : (F×Y)→L[ℝ](F×Y) := mfderiv IH IH (a ∘ b) (a p)
  have hK : K=L'.comp M := mfderiv_comp (a p)
    (ha.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))
  have hL : L'=L := congrArg (fun q : N => (show (F×Y)→L[ℝ](F×Y) from mfderiv IH IH a q)) hba
  have hId : K=ContinuousLinearMap.id ℝ (F×Y) := by
    dsimp [K]
    rw [hab,mfderiv_id]
    rfl
  rw [hId,hL] at hK
  intro v
  exact ⟨M v,(congrArg (fun U : (F×Y)→L[ℝ](F×Y) => U v) hK).symm⟩

/-- The actual signed native field is equivariant by uniqueness of
the true nondegenerate contraction, not an averaged field witness. -/
theorem actual_native_vector_signed_pencil_field_equivariant
    (φ : SmoothAction D G F Z) (σ Ω : Form (F×Y) N 2) (P : Form (F×Y) N 1)
    (s : ℝ) (g : G) (p : N)
    (h : actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine σ Ω s p))
    (h' : actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine σ Ω s (actualConstantClockAction φ g p)))
    (hσ : Form.pullback (E:=F×Y) (actualConstantClockAction (A:=VA) φ g) σ=σ)
    (hΩ : Form.pullback (E:=F×Y) (actualConstantClockAction (A:=VA) φ g) Ω=Ω)
    (hP : Form.pullback (E:=F×Y) (actualConstantClockAction (A:=VA) φ g) P=P) :
    let a : N→N := actualConstantClockAction φ g
    let L : (F×Y)→L[ℝ](F×Y) := mfderiv IH IH a p
    (show F×Y from actualNativeSignedPencilField σ Ω P s (a p))=L (actualNativeSignedPencilField σ Ω P s p) := by
  let a : N→N := actualConstantClockAction φ g
  let L : (F×Y)→L[ℝ](F×Y) := mfderiv IH IH a p
  let X : F×Y := actualNativeSignedPencilField σ Ω P s p
  let Q := actualNativeCouplingAffine σ Ω s
  have hAff : Form.pullback (E:=F×Y) a Q= (1-s)•Form.pullback (E:=F×Y) a σ+s•Form.pullback (E:=F×Y) a Ω := by
    funext q
    apply ContinuousAlternatingMap.ext
    intro w
    rfl
  have hQ : Form.pullback (E:=F×Y) a Q=Q := by rw [hAff,hσ,hΩ]; rfl
  change (show F×Y from actualNativeSignedPencilField σ Ω P s (a p))=L X
  symm
  apply actual_native_signed_pencil_solution_unique σ Ω P s (a p) h' (L X)
  intro v
  obtain ⟨u,rfl⟩ := actual_native_vector_clock_action_jet_surjective φ g p v
  have hQ₀ := congrArg (fun C : Form (F×Y) N 2 => Form.eval₂ C p X u) hQ
  have hP₀ := congrArg (fun C : Form (F×Y) N 1 => Form.eval₁ C p u) hP
  rw [actual_native_form_eval₂_pullback] at hQ₀
  rw [actual_native_form_eval₁_pullback] at hP₀
  change Form.eval₂ Q (a p) (L X) (L u)=-Form.eval₁ P (a p) (L u)
  rw [hQ₀,hP₀]
  exact actual_native_signed_pencil_contraction σ Ω P s p h u

#print axioms actual_native_vector_signed_pencil_field_horizontal
#print axioms actual_native_vector_clock_action_jet_surjective
#print axioms actual_native_vector_signed_pencil_field_equivariant
end CannasHarness.Smooth.Ch30BookCircle
