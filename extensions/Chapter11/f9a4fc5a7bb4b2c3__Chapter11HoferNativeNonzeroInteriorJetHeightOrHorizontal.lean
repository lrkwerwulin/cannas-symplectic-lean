import CannasHarness.Chapter11HoferNativeBishopSameC0TangentOutward

/-! At the very same inside jet, not on the whole window: strict
contact positivity for actual signed CR gives positive horizontal
area or a nonzero scalar height derivative. The latter rules out
the maximum boundary height at that actual inside point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 830000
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

private theorem native_left_jet_zero_on_actual_axes (U : P→L[ℝ]E)
    (hS : U domainS=0) (hT : U domainT=0) : U=0 := by
  apply ContinuousLinearMap.ext
  intro z
  have hZ : z.1 • domainS+z.2 • domainT=z := by
    apply Prod.ext <;> simp [domainS,domainT]
  change U z=0
  rw [←hZ,map_add,map_smul,map_smul,hS,hT,smul_zero,smul_zero,add_zero]

theorem native_hofer_true_CR_nonzero_interior_jet_positive_horizontal_or_height_deficit
    (α : Form E M 1) (X : SmoothVectorField E M) (hX : IsReebVectorField α X)
    (J : E→L[ℝ]E) (u : P→M) (a : P→ℝ) (b : ℝ) (x : P)
    (hCR : CylindricalCRAt α X J u a x)
    (hJ : ∀ v : E,Form.eval₁ α (u x) v=0→v≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) (u x) v (J v))
    (hTop : ∀ᶠ y in 𝓝 x,a y≤b)
    (hFull : ¬(fderiv ℝ a x=0 ∧ mfderiv IP IE u x=0)) :
    let H := Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) x domainS domainT
    0<H ∨ (H=0 ∧ fderiv ℝ a x≠0 ∧ 0<b-a x) := by
  let A := fderiv ℝ a x
  let U : P→L[ℝ]E := mfderiv IP IE u x
  let π := reebProjection α X (u x)
  let S := π (U domainS)
  let H := Form.eval₂ (Form.pullback (E:=P) u (Form.exteriorDerivative α)) x domainS domainT
  have hLiteral : H=Form.eval₂ (Form.exteriorDerivative α) (u x) (U domainS) (U domainT) := by
    unfold H Form.eval₂ Form.pullback
    change Form.exteriorDerivative α (u x) (fun i=>U (![domainS,domainT] i))=
      Form.exteriorDerivative α (u x) ![U domainS,U domainT]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hUT : π (U domainT)=J S := hCR.horizontal_t
  have hH : H=Form.eval₂ (Form.exteriorDerivative α) (u x) S (J S) := by
    rw [hLiteral,exterior_eq_on_reeb_projected_pair α X hX (u x)]
    change Form.eval₂ (Form.exteriorDerivative α) (u x) S (π (U domainT))=_
    rw [hUT]
  dsimp only
  by_cases hS : S=0
  · have hH₀ : H=0 := by
      rw [hH,hS,map_zero]
      let β : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α (u x)
      change β ![0,0]=0
      exact β.map_coord_zero 0 (show (![0,0] : Fin 2→E) 0=0 from rfl)
    have hA : A≠0 := by
      intro hA₀
      have hαS : Form.eval₁ α (u x) (U domainS)=0 := by
        have h : A domainT= -Form.eval₁ α (u x) (U domainS) := hCR.real_t
        rw [hA₀,zero_apply] at h
        exact neg_eq_zero.mp h.symm
      have hαT : Form.eval₁ α (u x) (U domainT)=0 := by
        have h : A domainS=Form.eval₁ α (u x) (U domainT) := hCR.real_s
        rw [hA₀,zero_apply] at h
        exact h.symm
      have hUs : π (U domainS)=U domainS := by
        change reebProjection α X (u x) (U domainS)=_
        rw [reebProjection_apply,hαS,zero_smul,sub_zero]
      have hUt : π (U domainT)=U domainT := by
        change reebProjection α X (u x) (U domainT)=_
        rw [reebProjection_apply,hαT,zero_smul,sub_zero]
      have hT₀ : π (U domainT)=0 := by rw [hUT,hS,map_zero]
      exact hFull ⟨hA₀,native_left_jet_zero_on_actual_axes U (hUs.symm.trans hS) (hUt.symm.trans hT₀)⟩
    have hGap : a x<b := by
      have hle : a x≤b := hTop.self_of_nhds
      apply lt_of_le_of_ne hle
      intro hEq
      have hMax : IsLocalMax a x := by
        rw [IsLocalMax]
        exact hTop.mono (fun _ hw=>hEq.symm ▸ hw)
      exact hA hMax.fderiv_eq_zero
    exact Or.inr ⟨hH₀,hA,sub_pos.mpr hGap⟩
  · have hα : Form.eval₁ α (u x) S=0 := reebProjection_in_contact_plane α X hX _ _
    apply Or.inl
    change 0<H
    rw [hH]
    exact hJ S hα hS

#print axioms native_hofer_true_CR_nonzero_interior_jet_positive_horizontal_or_height_deficit
end CannasHarness.Smooth.Ch11HoferNativeBoundary
