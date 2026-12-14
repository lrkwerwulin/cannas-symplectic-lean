import CannasHarness.Chapter30ActualCoisotropicNativeOrbitFirstJet
import CannasHarness.Chapter30ActualCoisotropicStabilizerFirstJet

/-! The actual pointwise coisotropic symplectic first jet
intertwines the original infinitesimal generators on the common
embedded manifold, hence preserves the genuine derivatives of all
moment components, even on directions normal to the embedding.
Values use the original common moment anchor. No smooth family of
first jets or comparison of open neighborhoods is asserted. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
open Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualNativeMomentFirstJet
open CannasHarness.Smooth.Ch30ActualFixedFibreJet

variable {D G W E F Z M N : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
local notation "IG" => 𝓘(ℝ,D)
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ID" => 𝓘(ℝ,D→L[ℝ]ℝ)

/-- Intertwining the two actual marked derivatives suffices to
intertwine all original infinitesimal generators at a marked point,
by two real orbit-map derivatives, not by a derivative of a
supplied ambient comparison. -/
theorem actual_sharedMark_firstJet_fundamental
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : Z→M) (i₁ : Z→N)
    (hi₀ : ContMDiff IZ IM ∞ i₀) (hi₁ : ContMDiff IZ IN ∞ i₁)
    (he₀ : ∀ g z, i₀ (a.action g z)=b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z)=b₁.action g (i₁ z))
    (z : Z) (e : E≃L[ℝ]F)
    (hMark : ∀ t : W, e ((mfderiv IZ IM i₀ z : W→L[ℝ]E) t) =
      (mfderiv IZ IN i₁ z : W→L[ℝ]F) t)
    (X : TangentSpace IG (1:G)) :
    e (b₀.fundamental X (i₀ z)) = b₁.fundamental X (i₁ z) := by
  have h₀ := actual_coisotropic_markedOrbit_fundamental_natural a b₀ i₀ hi₀ he₀ z X
  have h₁ := actual_coisotropic_markedOrbit_fundamental_natural a b₁ i₁ hi₁ he₁ z X
  exact (congrArg e h₀.symm).trans ((hMark (a.fundamental X z)).trans h₁)

/-- All scalar differential comparisons identify the actual
continuous-linear differential into the whole dual, not only a
restricted covector on the marked tangent. -/
theorem actual_nativeLieDual_mfderiv_comp_of_all_components
    (μ₀ : M→D→L[ℝ]ℝ) (μ₁ : N→D→L[ℝ]ℝ) (p : M) (q : N)
    (h₀ : MDifferentiableAt IM ID μ₀ p) (h₁ : MDifferentiableAt IN ID μ₁ q)
    (L : E→L[ℝ]F)
    (h : ∀ (X : D) (v : E),
      (mfderiv IN IR (fun y ↦ μ₁ y X) q : F→L[ℝ]ℝ) (L v) =
        (mfderiv IM IR (fun x ↦ μ₀ x X) p : E→L[ℝ]ℝ) v) :
    (mfderiv IN ID μ₁ q : F→L[ℝ](D→L[ℝ]ℝ)).comp L =
      (mfderiv IM ID μ₀ p : E→L[ℝ](D→L[ℝ]ℝ)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro X
  exact (actual_nativeLieDual_momentComponent_mfderiv μ₁ q h₁ X (L v)).symm.trans
    ((h X v).trans (actual_nativeLieDual_momentComponent_mfderiv μ₀ p h₀ X v))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- The exact original positive-sign Hamiltonian equation and a
pointwise symplectic first jet imply the scalar moment-derivative
identity for every Lie-algebra direction and every ambient tangent.
Equality of the moment values is neither assumed nor derived here. -/
theorem actual_hamiltonian_firstJet_momentComponent_mfderiv
    (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (μ₀ : M→D→L[ℝ]ℝ) (μ₁ : N→D→L[ℝ]ℝ)
    (hμ₀ : IsMomentMap b₀ ω₀ μ₀) (hμ₁ : IsMomentMap b₁ ω₁ μ₁)
    (p : M) (q : N) (e : E≃L[ℝ]F)
    (hOrb : ∀ X : TangentSpace IG (1:G), e (b₀.fundamental X p) = b₁.fundamental X q)
    (hForm : ∀ v w : E, Form.eval₂ ω₁.form q (e v) (e w) = Form.eval₂ ω₀.form p v w)
    (X : TangentSpace IG (1:G)) (v : E) :
    (mfderiv IN IR (fun y ↦ μ₁ y X) q : F→L[ℝ]ℝ) (e v) =
      (mfderiv IM IR (fun x ↦ μ₀ x X) p : E→L[ℝ]ℝ) v := by
  calc
    (mfderiv IN IR (fun y ↦ μ₁ y X) q : F→L[ℝ]ℝ) (e v) =
        Form.eval₂ ω₁.form q (b₁.fundamental X q) (e v) :=
      hμ₁.hamiltonian X q (e v)
    _ = Form.eval₂ ω₁.form q (e (b₀.fundamental X p)) (e v) :=
      congrArg (fun w : F ↦ Form.eval₂ ω₁.form q w (e v)) (hOrb X).symm
    _ = Form.eval₂ ω₀.form p (b₀.fundamental X p) v :=
      hForm (b₀.fundamental X p) v
    _ = (mfderiv IM IR (fun x ↦ μ₀ x X) p : E→L[ℝ]ℝ) v :=
      (hμ₀.hamiltonian X p v).symm

variable [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ,D) ∞ G] [T2Space G] [T2Space Z] [IsTopologicalGroup G] [CompactSpace G]

/-- The *same* constructed original first jet fixes the common
marked derivative, is symplectic and stabilizer-equivariant,
intertwines every original infinitesimal generator and matches both
the anchored moment values and the full Lie-dual native differential.
This is one pointwise jet, not a germ of an ambient map. -/
theorem exists_actual_original_coisotropic_momentMatched_firstJet
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : Z→M) (i₁ : Z→N)
    (hi₀ : IsSmoothEmbedding (E:=E) (F:=W) i₀)
    (hi₁ : IsSmoothEmbedding (E:=F) (F:=W) i₁)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (hPres₀ : b₀.IsSymplectic ω₀) (hPres₁ : b₁.IsSymplectic ω₁)
    (hCommon : Form.pullback (E:=W) (F:=E) i₀ ω₀.form = Form.pullback (E:=W) (F:=F) i₁ ω₁.form)
    (μ₀ : M→D→L[ℝ]ℝ) (μ₁ : N→D→L[ℝ]ℝ)
    (hμ₀ : IsMomentMap b₀ ω₀ μ₀) (hμ₁ : IsMomentMap b₁ ω₁ μ₁)
    (hAnchor : μ₀ ∘ i₀ = μ₁ ∘ i₁)
    (z : Z)
    (hc : ∀ v : E, (∀ t : W, Form.eval₂ ω₀.form (i₀ z) v ((mfderiv IZ IM i₀ z : W→L[ℝ]E) t) = 0) →
      ∃ t : W, (mfderiv IZ IM i₀ z : W→L[ℝ]E) t = v)
    (hDim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ e : E≃L[ℝ]F,
      (∀ t : W, e ((mfderiv IZ IM i₀ z : W→L[ℝ]E) t) = (mfderiv IZ IN i₁ z : W→L[ℝ]F) t) ∧
      (∀ v w : E, Form.eval₂ ω₁.form (i₁ z) (e v) (e w) = Form.eval₂ ω₀.form (i₀ z) v w) ∧
      (∀ (g : a.stabilizer z) (v : E),
        e ((mfderiv IM IM (b₀.action g.val) (i₀ z) : E→L[ℝ]E) v) =
          (mfderiv IN IN (b₁.action g.val) (i₁ z) : F→L[ℝ]F) (e v)) ∧
      (∀ X : TangentSpace IG (1:G), e (b₀.fundamental X (i₀ z)) = b₁.fundamental X (i₁ z)) ∧
      μ₀ (i₀ z) = μ₁ (i₁ z) ∧
      (mfderiv IN ID μ₁ (i₁ z) : F→L[ℝ](D→L[ℝ]ℝ)).comp e.toContinuousLinearMap =
        (mfderiv IM ID μ₀ (i₀ z) : E→L[ℝ](D→L[ℝ]ℝ)) ∧
      ∀ (X : TangentSpace IG (1:G)) (v : E),
        (mfderiv IN IR (fun y ↦ μ₁ y X) (i₁ z) : F→L[ℝ]ℝ) (e v) =
          (mfderiv IM IR (fun x ↦ μ₀ x X) (i₀ z) : E→L[ℝ]ℝ) v := by
  obtain ⟨e,hMark,hForm,hStab⟩ := exists_actual_original_coisotropic_stabilizer_firstJet
    a b₀ b₁ i₀ i₁ hi₀ hi₁ he₀ he₁ ω₀ ω₁ hPres₀ hPres₁ hCommon z hc hDim
  have hOrb := actual_sharedMark_firstJet_fundamental a b₀ b₁ i₀ i₁ hi₀.1.1 hi₁.1.1 he₀ he₁ z e hMark
  have hComp := actual_hamiltonian_firstJet_momentComponent_mfderiv
    b₀ b₁ ω₀ ω₁ μ₀ μ₁ hμ₀ hμ₁ (i₀ z) (i₁ z) e hOrb hForm
  have hd := actual_nativeLieDual_mfderiv_comp_of_all_components μ₀ μ₁ (i₀ z) (i₁ z)
    (hμ₀.smooth.mdifferentiableAt (by simp)) (hμ₁.smooth.mdifferentiableAt (by simp))
    e.toContinuousLinearMap hComp
  exact ⟨e,hMark,hForm,hStab,hOrb,congrFun hAnchor z,hd,hComp⟩

#print axioms actual_sharedMark_firstJet_fundamental
#print axioms actual_nativeLieDual_mfderiv_comp_of_all_components
#print axioms actual_hamiltonian_firstJet_momentComponent_mfderiv
#print axioms exists_actual_original_coisotropic_momentMatched_firstJet
end CannasHarness.Smooth.Ch30ActualNativeMomentFirstJet
