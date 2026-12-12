import CannasHarness.Chapter18ActualClosedStripContractionPrimitive

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Bundle Manifold
open scoped Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch18RadialPrimitive
open CannasHarness.Smooth.Ch18ActualFlowPreservation

section Native
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IR IE

theorem audit_actual_given_closed_strip_normalized_primitive
    (a : Form E M 1) (haS : Form.IsSmooth a) (haC : Form.IsClosed a)
    (Γ : ℝ×M→M) (U : Set M) (p : M) (hU : IsOpen U) (hp : p∈U)
    (hSm : ContMDiffOn IP IE ∞ Γ ((Icc (0:ℝ) 1)×ˢU))
    (hStay : MapsTo Γ ((Icc (0:ℝ) 1)×ˢU) U)
    (h0 : ∀ x∈U, Γ (0,x)=p) (h1 : ∀ x∈U, Γ (1,x)=x) :
    ∃ P : M→ℝ, ContMDiffOn IE IR ∞ P U ∧ P p=0 ∧
      (∀ x∈U, ∀ v : TangentSpace IE x, mfderiv IE IR P x v=a x ![v]) ∧
      ∀ Q : M→ℝ, ContMDiffOn IE IR ∞ Q U → Q p=0 →
        (∀ x∈U, ∀ v : TangentSpace IE x, mfderiv IE IR Q x v=a x ![v]) → EqOn P Q U := by
  let hΓ : ActualNativeSmoothContractionOn (E:=E) Γ U p := ⟨hU,hp,hSm,hStay,h0,h1⟩
  let P := actualSmoothContractionPrimitive a Γ p
  obtain ⟨hPS,hP0,hPD⟩ := actual_smooth_contraction_closed_one_form_primitive a haS haC hΓ
  refine ⟨P,hPS,hP0,hPD,fun Q hQS hQ0 hQD => ?_⟩
  exact actual_smooth_contraction_normalized_primitive_unique hΓ P Q hPS hQS hP0 hQ0
    (fun x hx v => (hPD x hx v).trans (hQD x hx v).symm)

theorem audit_actual_given_smooth_contraction_hamiltonian_sign
    (w : SymplecticForm E M) (X : (x : M)→TangentSpace IE x)
    (hLocal : ∀ x : M, ∃ (Φ : ℝ×M→M) (T : Set ℝ) (V : Set M),
      x∈V ∧ ActualOriginalLocalFlowOn X Φ T V ∧ ActualOriginalLocalFlowPreserves w Φ T V)
    (Γ : ℝ×M→M) (U : Set M) (p : M) (hΓ : ActualNativeSmoothContractionOn (E:=E) Γ U p) :
    ∃ P : M→ℝ, ContMDiffOn IE IR ∞ P U ∧ P p=0 ∧
      ∀ x∈U, ∀ v : TangentSpace IE x, w.form x ![X x,v]=mfderiv IE IR P x v :=
  actual_smoothly_contracted_open_hamiltonian_of_preserving_germs w X hLocal hΓ
end Native

/-- Literal nonrelative example: the center 0 moves at t=1/2.
The full closed-strip theorem, not a fixed-center deformation
retraction, supplies a genuine primitive. -/
theorem audit_actual_closed_strip_can_move_its_center
    (a : Form ℝ ℝ 1) (haS : Form.IsSmooth a) (haC : Form.IsClosed a) :
    let Γ : ℝ×ℝ→ℝ := fun q => q.1*q.2+q.1*(1-q.1)
    Γ (1/2,0)=1/4 ∧
    ∃ P : ℝ→ℝ, ContDiff ℝ ∞ P ∧ P 0=0 ∧ ∀ x : ℝ, deriv P x=a x ![(1:ℝ)] := by
  let Γ : ℝ×ℝ→ℝ := fun q => q.1*q.2+q.1*(1-q.1)
  have hC : ContDiff ℝ ∞ Γ :=
    (contDiff_fst.mul contDiff_snd).add (contDiff_fst.mul (contDiff_const.sub contDiff_fst))
  have hM : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ Γ := by
    rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact hC.contMDiff
  have hΓ : ActualNativeSmoothContractionOn (E:=ℝ) Γ (univ : Set ℝ) 0 := by
    refine ⟨isOpen_univ,mem_univ _,hM.contMDiffOn,fun _ _ => mem_univ _,?_,?_⟩
    · intro x _
      simp [Γ]
    · intro x _
      simp [Γ]
  refine ⟨by norm_num [Γ],?_⟩
  let P := actualSmoothContractionPrimitive a Γ 0
  obtain ⟨hS,h0,hD⟩ := actual_smooth_contraction_closed_one_form_primitive a haS haC hΓ
  refine ⟨P,contDiffOn_univ.mp hS.contDiffOn,h0,?_⟩
  intro x
  rw [← fderiv_apply_one_eq_deriv,← mfderiv_eq_fderiv]
  exact hD x (mem_univ _) (1:ℝ)

#print axioms audit_actual_given_closed_strip_normalized_primitive
#print axioms audit_actual_given_smooth_contraction_hamiltonian_sign
#print axioms audit_actual_closed_strip_can_move_its_center
