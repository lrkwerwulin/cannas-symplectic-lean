import CannasHarness.Chapter11HoferNativeBishopPositiveHorizontalPatchSeamGap

/-! The actual signed seam equation, with zero tangential height
derivative: a nonzero full native jet is either genuinely horizontal
or is a longitudinal Reeb pair. The latter sign uses an independently
obtained nonnegative outward height derivative, not a convention. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 850000
noncomputable section
open Set Filter Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

private theorem native_hofer_two_zero_coordinate_jets
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (A : P→L[ℝ]Z)
    (hs : A domainS=0) (ht : A domainT=0) : A=0 := by
  apply ContinuousLinearMap.ext
  intro y
  have hy : y.1 • domainS+y.2 • domainT=y := by
    apply Prod.ext <;> simp [domainS,domainT]
  change A y=0
  rw [←hy,map_add,map_smul,map_smul,hs,ht,smul_zero,smul_zero,add_zero]

/-- True signed cylindrical CR at the same fixed-height seam point.
The horizontal branch does not assume Reeb transversality of the
filling. In the other branch the original outward orientation is
needed to conclude positive, rather than just nonzero, speed. -/
theorem native_hofer_nonzero_full_seam_jet_horizontal_or_positive_signed_height
    (α : Form E M 1) (X : SmoothVectorField E M) (hX : IsReebVectorField α X)
    (J : E→L[ℝ]E) (u : P→M) (a : P→ℝ) (z : P)
    (hCR : CylindricalCRAt α X J u a z)
    (hJ : ∀ v : E,Form.eval₁ α (u z) v=0→v≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) (u z) v (J v))
    (ht : fderiv ℝ a z domainT=0)
    (hOut : 0≤fderiv ℝ a z domainS)
    (hFull : ¬(fderiv ℝ a z=0 ∧ mfderiv IP IE u z=0)) :
    let U := mfderiv IP IE u z
    let H := Form.eval₂ (Form.exteriorDerivative α) (u z) (U domainS) (U domainT)
    (U domainS≠0 ∧ 0<H) ∨
      (U domainS=0 ∧ H=0 ∧ 0<fderiv ℝ a z domainS ∧
        U domainT=(fderiv ℝ a z domainS) • (show E from X.atPoint (u z))) := by
  let A := fderiv ℝ a z
  let U := mfderiv IP IE u z
  let X₀ : E := X.atPoint (u z)
  obtain ⟨hαS,_,hJet⟩ := native_hofer_real_seam_CR_signed_contact_jet α X J u a z hCR ht
  change U domainT=A domainS • X₀+J (U domainS) at hJet
  dsimp only
  by_cases hS : U domainS=0
  · have hT : U domainT=A domainS • X₀ := by
      simpa only [hS,map_zero,add_zero] using hJet
    have ha : A domainS≠0 := by
      intro h
      have hT₀ : U domainT=0 := by rw [hT,h,zero_smul]
      exact hFull ⟨native_hofer_two_zero_coordinate_jets A h ht,
        native_hofer_two_zero_coordinate_jets (Z:=E) U hS hT₀⟩
    have hπ : reebProjection α X (u z) (U domainS)=0 := by rw [hS,map_zero]
    refine Or.inr ⟨hS,?_,lt_of_le_of_ne hOut (Ne.symm ha),hT⟩
    change Form.eval₂ (Form.exteriorDerivative α) (u z) (U domainS) (U domainT)=0
    rw [exterior_eq_on_reeb_projected_pair α X hX (u z),hCR.horizontal_t,hπ,map_zero]
    let β : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α (u z)
    change β ![0,0]=0
    exact β.map_coord_zero 0 (show (![0,0] : Fin 2→E) 0=0 from rfl)
  · refine Or.inl ⟨hS,?_⟩
    have hπ : reebProjection α X (u z) (U domainS)=U domainS := by
      rw [reebProjection_apply,show Form.eval₁ α (u z) (U domainS)=0 from hαS,zero_smul,sub_zero]
    change 0<Form.eval₂ (Form.exteriorDerivative α) (u z) (U domainS) (U domainT)
    rw [exterior_eq_on_reeb_projected_pair α X hX (u z),hCR.horizontal_t,hπ]
    exact hJ _ hαS hS

#print axioms native_hofer_nonzero_full_seam_jet_horizontal_or_positive_signed_height
end CannasHarness.Smooth.Ch11HoferNativeBoundary
