import CannasHarness.Chapter30ActualNativeMarkedAtlasAdapter

/-! Genuine physical level restriction and affine reduction
from the actual signed full-tangent tube formula of 30.6.
The slice tensor, reduced form and its nondegeneracy are
consequences, not assumptions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
universe u
variable {E F H M Z : Type*} {B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace B] [ChartedSpace H B]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local notation "IH" => 𝓘(ℝ,F×ℝ)

theorem book_native_eval_two_form_pullback (f : Z→M) (A : Form E M 2) (z : Z) (u v : F) :
    Form.eval₂ (Form.pullback f A) z u v=
      Form.eval₂ A (f z) ((show F→L[ℝ]E from mfderiv IF IE f z) u)
        ((show F→L[ℝ]E from mfderiv IF IE f z) v) := by
  let L : F→L[ℝ]E := mfderiv IF IE f z
  change A (f z) (fun i => L (![u,v] i))=A (f z) ![L u,L v]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem book_native_eval_two_form_sub_smul (A C : Form F Z 2) (a : ℝ) (z : Z) (u v : F) :
    Form.eval₂ (A-a • C) z u v=Form.eval₂ A z u v-a*Form.eval₂ C z u v := rfl

theorem book_native_two_form_ext_of_eval (A C : Form F Z 2) (z : Z)
    (h : ∀ u v : F,Form.eval₂ A z u v=Form.eval₂ C z u v) : A z=C z := by
  apply ContinuousAlternatingMap.ext
  intro v
  have he : ![v 0,v 1]=v := by
    funext i
    fin_cases i <;> rfl
  have hh := h (v 0) (v 1)
  change A z ![v 0,v 1]=C z ![v 0,v 1] at hh
  rwa [he] at hh

variable {μ : M→ℝ} {hμ : Continuous μ} {c : ℝ} {i₀ : Z→M}
local notation "Band" => BookNativeRawMomentBand (E:=E) (F:=F) μ hμ c i₀

/-- Input is evaluation of the full ambient pullback tensor
on all two tangent vectors, including the clock term. It is
the exact signed tensor of the 30.6 tube, not a slice identity. -/
def BookNativeRawMomentBand.SignedTensor (d : Band)
    (w : Form E M 2) (σ : Form F Z 2) (α : Form F Z 1) : Prop :=
  ∀ (p : Z×BookNativeMomentClock c) (u v : F×ℝ),
    Form.eval₂ (Form.pullback (E:=F×ℝ) d.map w) p u v=
      Form.eval₂ σ p.1 u.1 v.1-(p.2:ℝ)*Form.eval₂ (Form.exteriorDerivative α) p.1 u.1 v.1+
        Form.eval₁ α p.1 u.1*v.2-u.2*Form.eval₁ α p.1 v.1

theorem BookNativeRawMomentBand.slice_form_eq (d : Band)
    (w : Form E M 2) (σ : Form F Z 2) (α : Form F Z 1) (h : d.SignedTensor w σ α)
    (t : BookNativeMomentClock c) :
    (Form.pullback (E:=F) (d.slice t) w : Form F Z 2)=σ-(t:ℝ) • Form.exteriorDerivative α := by
  funext z
  apply book_native_two_form_ext_of_eval
  intro u v
  rw [book_native_eval_two_form_pullback,
    d.slice_derivative t z u,d.slice_derivative t z v,book_native_eval_two_form_sub_smul]
  change Form.eval₂ w (d.map (z,t)) _ _=_
  rw [←book_native_eval_two_form_pullback (E:=E) (F:=F×ℝ) d.map w (z,t) (u,0) (v,0)]
  rw [h (z,t) (u,0) (v,0)]
  simp

theorem book_native_raw_quotient_affine_pullback
    (π : Z→B) (omega κ : Form H B 2) (α : Form F Z 1) (t : ℝ)
    (hκ : Form.exteriorDerivative α=Form.pullback π κ) :
    (Form.pullback (E:=F) π (omega-t • κ) : Form F Z 2)=
      Form.pullback π omega-t • Form.exteriorDerivative α := by
  funext z
  apply book_native_two_form_ext_of_eval
  intro u v
  rw [book_native_eval_two_form_pullback,book_native_eval_two_form_sub_smul,
    book_native_eval_two_form_sub_smul,book_native_eval_two_form_pullback,hκ,
    book_native_eval_two_form_pullback]

variable {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace ℝ G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ Z] [IsManifold 𝓘(ℝ,H) ∞ B]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
  {π : Z→B} {φ : SmoothAction ℝ G F Z}
local notation "Raw" => BookNativeRawRealPrincipalCharts (H:=H) π φ

omit [IsManifold 𝓘(ℝ,F) ∞ Z] [IsManifold 𝓘(ℝ,H) ∞ B] [FiniteDimensional ℝ H] in
/-- The ambient symplectic form forces nondegeneracy on the
actual affine quotient. A genuine chart section gives the
tangent lift; the real normalization removes its vertical
connection component without changing its base-vector image. -/
theorem book_native_raw_band_affine_nondegenerate
    (d : Band) (P : Raw) (w : SymplecticForm E M) (omega κ : Form H B 2)
    (α : Form F Z 1) (hκ : Form.exteriorDerivative α=Form.pullback π κ)
    (hNorm : ∀ z,Form.eval₁ (E:=F) α z (bookNativeRealCircleOrbitJet (F:=F) φ z)=1)
    (hTensor : d.SignedTensor w.form (Form.pullback π omega) α)
    (t : BookNativeMomentClock c) :
    (omega-(t:ℝ) • κ).IsNondegenerate := by
  let ρ := omega-(t:ℝ) • κ
  have hρ := book_native_raw_quotient_affine_pullback π omega κ α (t:ℝ) hκ
  intro b u hu
  obtain ⟨j,hj⟩ := P.cover.covers b
  let z := P.sec j b
  let L : F→L[ℝ]H := mfderiv IF IB π z
  let R : H→L[ℝ]F := mfderiv IB IF (P.sec j) b
  let X := bookNativeRealCircleOrbitJet (F:=F) φ z
  let a := bookNativeRawOneCovector α z
  let v := R u-a (R u) • X
  have hz : π z=b := P.secProject j b hj
  have hProj : L (R u)=u := by
    have he : π ∘ P.sec j =ᶠ[𝓝 b] id := by
      filter_upwards [(P.cover.open_opens j).mem_nhds hj] with y hy
      exact P.secProject j y hy
    have h := mfderiv_comp b (P.projectionSmooth.mdifferentiableAt (by simp))
      (((P.secSmooth j).contMDiffAt ((P.cover.open_opens j).mem_nhds hj)).mdifferentiableAt (by simp))
    rw [he.mfderiv_eq (I:=IB) (I':=IB),mfderiv_id] at h
    exact (DFunLike.congr_fun h u).symm
  have hX : L X=0 := P.real_orbit_is_vertical z
  have hvπ : L v=u := by simp only [v,map_sub,map_smul,hProj,hX,smul_zero,sub_zero]
  have haX : a X=1 := (book_native_raw_one_covector_apply α z X).trans (hNorm z)
  have hva : Form.eval₁ α z v=0 := by
    rw [←book_native_raw_one_covector_apply]
    change a (R u-a (R u) • X)=0
    rw [map_sub,map_smul,haX,smul_eq_mul,mul_one,sub_self]
  let p : Z×BookNativeMomentClock c := (z,t)
  let J : (F×ℝ)→L[ℝ]E := mfderiv IH IE d.map p
  have hB (q : F×ℝ) : Form.eval₂ (Form.pullback (E:=F×ℝ) d.map w.form) p (v,0) q=0 := by
    have hline : Form.eval₂ (Form.pullback π omega) z v q.1-
        (t:ℝ)*Form.eval₂ (Form.exteriorDerivative α) z v q.1=0 := by
      rw [←book_native_eval_two_form_sub_smul,←hρ,book_native_eval_two_form_pullback]
      change Form.eval₂ ρ (π z) (L v) (L q.1)=0
      rw [hvπ,hz]
      exact hu (L q.1)
    rw [hTensor p (v,0) q]
    change (Form.eval₂ (Form.pullback π omega) z v q.1-
      (t:ℝ)*Form.eval₂ (Form.exteriorDerivative α) z v q.1)+
      Form.eval₁ α z v*q.2-0*Form.eval₁ α z q.1=0
    simp only [hline,hva,zero_mul,add_zero,sub_zero]
  have hR (y : E) : Form.eval₂ w.form (d.map p) (J (v,0)) y=0 := by
    obtain ⟨q,rfl⟩ := (d.map_derivative_bijective p).surjective y
    exact (book_native_eval_two_form_pullback (F:=F×ℝ) (E:=E) d.map w.form p (v,0) q).symm.trans (hB q)
  have hJ := w.isSymplectic.2.2 (d.map p) (J (v,0)) hR
  have hv0 := congrArg Prod.fst ((d.map_derivative_bijective p).injective (hJ.trans J.map_zero.symm))
  change v=0 at hv0
  rw [hv0,map_zero] at hvπ
  exact hvπ.symm

omit [IsManifold 𝓘(ℝ,F) ∞ Z] in
/-- Actual quotient reduction and its genuine symplectic form
on the original native base, with no supplied level form. -/
theorem book_native_raw_band_affine_reduced
    (d : Band) (P : Raw) (w : SymplecticForm E M) (ω₀ : SymplecticForm H B)
    (α : Form F Z 1) (κ : Form H B 2) (hκs : κ.IsSmooth) (hκc : κ.IsClosed)
    (hκ : Form.exteriorDerivative α=Form.pullback π κ)
    (hNorm : ∀ z,Form.eval₁ (E:=F) α z (bookNativeRealCircleOrbitJet (F:=F) φ z)=1)
    (hTensor : d.SignedTensor w.form (Form.pullback π ω₀.form) α)
    (t : BookNativeMomentClock c) :
    (ω₀.form-(t:ℝ) • κ).IsSymplectic ∧
      (Form.pullback (d.slice t) w.form : Form F Z 2)=Form.pullback π (ω₀.form-(t:ℝ) • κ) := by
  let v := bookNativeClosedTwoFromForm ω₀.form ω₀.isSymplectic.1 ω₀.isSymplectic.2.1 -
    (t:ℝ) • bookNativeClosedTwoFromForm κ hκs hκc
  refine ⟨⟨v.1.2,book_native_closed_two_actual_closed v,
      book_native_raw_band_affine_nondegenerate d P w ω₀.form κ α hκ hNorm hTensor t⟩,?_⟩
  exact (d.slice_form_eq w.form _ α hTensor t).trans
    (book_native_raw_quotient_affine_pullback π ω₀.form κ α (t:ℝ) hκ).symm

#print axioms BookNativeRawMomentBand.slice_form_eq
#print axioms book_native_raw_quotient_affine_pullback
#print axioms book_native_raw_band_affine_nondegenerate
#print axioms book_native_raw_band_affine_reduced
end CannasHarness.Smooth.Ch30NativeChern
