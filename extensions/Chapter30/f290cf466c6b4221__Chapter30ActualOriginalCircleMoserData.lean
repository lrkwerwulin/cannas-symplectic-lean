import CannasHarness.Chapter30ActualCircleSignedMoserField

/-! The original proper Hamiltonian circle, actual smooth moment
tube and supplied normalized invariant connection yield true
relative Moser data, including the constructed native inverse
field, actual moment derivative zero, exact sign and covariance. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativePullback

variable {δ : ℝ} {G E Z M F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G] [PreconnectedSpace G]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR
local notation "IT" => ModelWithCorners.prod IR IH
local notation "N" => Z×nativeMomentInterval δ
local notation "Alt2" => ((F×ℝ) [⋀^Fin 2]→L[ℝ] ℝ)

local instance (priority := 10) actualOriginalMoserProduct : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)
local instance actualOriginalMoserManifold : IsManifold IH ∞ N := by
  have h : IsManifold IZ ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- Genuine Moser data and conclusion on the time-moment strip.
The constructor below discharges all of these fields from the
original normalizations. -/
structure ActualCircleMoserPencilData
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (ε : ℝ) : Prop where
  radius_pos : 0<ε
  radius_lt : ε<δ
  model_smooth : σ.IsSmooth
  model_closed : σ.IsClosed
  original_smooth : Γ.IsSmooth
  primitive_smooth : P.IsSmooth
  exact_native : Form.exteriorDerivative P=Γ-σ
  field_smooth : ContMDiffOn IT (IH).tangent ∞
    (fun q : ℝ×N => (⟨q.2,actualNativeOriginalRelativeMoserField Γ σ P q.1 q.2⟩ : TangentBundle IH N))
    {q : ℝ×N | q.1∈Ioo (-1:ℝ) 2 ∧ |(q.2.2:ℝ)|<ε}
  field_sign : ∀ s∈Icc (-1:ℝ) 2, ∀ (p : N), |(p.2:ℝ)|<ε → ∀ v : F×ℝ,
    Form.eval₂ (actualNativeCouplingAffine Γ σ (1-s)) p
      (actualNativeOriginalRelativeMoserField Γ σ P s p) v=-Form.eval₁ P p v
  field_zero_moment : ∀ s∈Icc (-1:ℝ) 2, ∀ (p : N), |(p.2:ℝ)|<ε →
    (show F×ℝ from actualNativeOriginalRelativeMoserField Γ σ P s p).2=0
  field_zero_self_pair : ∀ s∈Icc (-1:ℝ) 2, ∀ (p : N), |(p.2:ℝ)|<ε →
    Form.eval₁ P p (actualNativeOriginalRelativeMoserField Γ σ P s p)=0
  field_zero_original : ∀ (z : Z) (s : ℝ), actualNativeOriginalRelativeMoserField Γ σ P s (z,t₀)=0
  field_equivariant : ∀ (g : G) (s : ℝ), s∈Icc (-1:ℝ) 2 → ∀ (p : N), |(p.2:ℝ)|<ε →
    let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
    (show F×ℝ from actualNativeOriginalRelativeMoserField Γ σ P s (a p))=
      (show (F×ℝ)→L[ℝ] (F×ℝ) from mfderiv IH IH a p)
        (actualNativeOriginalRelativeMoserField Γ σ P s p)

theorem actual_original_circle_moser_pencil_data
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ g z, i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E→L[ℝ] ℝ from mfderiv IE IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (f : N→M) (hf : ContMDiff IZ IE ∞ f)
    (hEq : ∀ g z t,f (φ.action g z,t)=ψ.action g (f (z,t)))
    (hMoment : ∀ z t, μ (f (z,t))=(t:ℝ))
    (t₀ : nativeMomentInterval δ) (h0 : t₀.val=0)
    (hZero : ∀ z, f (z,t₀)=i.inclusion z)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hαInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v) :
    let β : Form F Z 2 := Form.pullback i.inclusion w.form
    let Γ : Form (F×ℝ) N 2 := Form.pullback f w.form
    let σ := actualNativeCouplingForm (δ:=δ) β α
    let P := actualNativeFlatCircleRelativePrimitive (Γ-σ)
    ∃ ε : ℝ, ActualCircleMoserPencilData φ Γ σ P t₀ ε := by
  dsimp only
  let β : Form F Z 2 := Form.pullback i.inclusion w.form
  let Γ : Form (F×ℝ) N 2 := Form.pullback f w.form
  let σ := actualNativeCouplingForm (δ:=δ) β α
  let P := actualNativeFlatCircleRelativePrimitive (Γ-σ)
  have h := actual_original_circle_invariant_relative_data ψ φ w hψ μ hμ i hLevel hI hFree hHam
    f hf hEq hMoment t₀ h0 hZero α hα hNorm hαInv
  obtain ⟨hP,hInv,ε,hε,hεδ,hND⟩ := h
  have hf' : ContMDiff IH IE ∞ f := by rw [modelWithCornersSelf_prod]; exact hf
  have hΓ : Γ.IsSmooth := native_pullback_smooth f hf' w.form w.isSymplectic.1
  have hβ : β.IsSmooth := native_pullback_smooth i.inclusion i.closedEmbedding.1.1 w.form w.isSymplectic.1
  have hβc : β.IsClosed := native_pullback_closed i.inclusion i.closedEmbedding.1.1 w.form
    w.isSymplectic.1 w.isSymplectic.2.1
  have hσ : σ.IsSmooth ∧ σ.IsClosed := actual_native_coupling_form_smooth_closed β hβ hβc α hα
  have hΘ (s : ℝ) (hs : s∈Icc (-1:ℝ) 2) (p : N) (hp : |(p.2:ℝ)|<ε) :
      actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine Γ σ (1-s) p) :=
    hND (1-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩ p hp
  have hGen (s : ℝ) (p : N) (v : F×ℝ) :
      Form.eval₂ (actualNativeCouplingAffine Γ σ (1-s)) p (φ.fundamental (1:ℝ) p.1,0) v=v.2 := by
    let J : F×ℝ := (φ.fundamental (1:ℝ) p.1,0)
    have hΓH : Form.eval₂ Γ p J v=v.2 := by
      rw [show Form.eval₂ Γ p J v=_ from actual_native_form_eval₂_pullback f w.form p J v,
        modelWithCornersSelf_prod]
      exact actual_smooth_tube_pulled_hamiltonian ψ φ w μ hμ δ f hf hEq hMoment hHam p v
    have hσH : Form.eval₂ σ p J v=v.2 :=
      actual_native_coupling_has_time_hamiltonian φ β α hα hNorm hαInv
        (actual_original_free_level_form_annihilates_fundamental ψ φ w μ hμ i hLevel hI hFree hHam) p v
    change (1-(1-s))*Form.eval₂ Γ p J v+(1-s)*Form.eval₂ σ p J v=v.2
    rw [hΓH,hσH]
    ring
  refine ⟨ε,⟨hε,hεδ,hσ.1,hσ.2,hΓ,hP.1,hP.2.1,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (actual_native_original_relative_moser_field_smoothOn Γ σ hΓ hσ.1 P hP.1).mono
      (fun q hq => hΘ q.1 ⟨hq.1.1.le,hq.1.2.le⟩ q.2 hq.2)
  · intro s hs p hp v
    exact actual_native_signed_pencil_contraction Γ σ P (1-s) p (hΘ s hs p hp) v
  · intro s hs p hp
    exact (actual_native_circle_signed_pencil_field_horizontal Γ σ P (1-s) p
      (φ.fundamental (1:ℝ) p.1,0) (hΘ s hs p hp) (hGen s p) (hP.2.2.2 p)).1
  · intro s hs p hp
    exact (actual_native_circle_signed_pencil_field_horizontal Γ σ P (1-s) p
      (φ.fundamental (1:ℝ) p.1,0) (hΘ s hs p hp) (hGen s p) (hP.2.2.2 p)).2
  · intro z s
    exact actual_native_signed_pencil_field_zero_of_primitive_zero Γ σ P (1-s) (z,t₀) (hP.2.2.1 z)
  · intro g s hs p hp
    let a := (actualNativeCircleCylinderAction (δ:=δ) φ).action g
    have hpa : |((a p).2:ℝ)|<ε := hp
    exact actual_native_circle_signed_pencil_field_equivariant φ g Γ σ P (1-s) p
      (hΘ s hs p hp) (hΘ s hs (a p) hpa) (hInv g).1 ((hInv g).2 (1-s))

#print axioms actual_original_circle_moser_pencil_data
end CannasHarness.Smooth.Ch30ActualCircleCoupling
