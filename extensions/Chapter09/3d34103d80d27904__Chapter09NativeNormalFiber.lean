import CannasHarness.Chapter09NormalLinear
import CannasHarness.Chapter13RawTwoFormPairing
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeNormalFiber
open CannasHarness.Linear Ch09NormalLinear Ch13RawTwoFormPairing
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

def tangentImage (S : ClosedSubmanifold F N E M) (p : N) : Submodule ℝ E :=
  (show F →L[ℝ] E from mfderiv IF IE S.inclusion p).toLinearMap.range

def tangentEquiv (S : ClosedSubmanifold F N E M) (p : N) :
    F ≃ₗ[ℝ] tangentImage S p :=
  LinearEquiv.ofInjective (mfderiv IF IE S.inclusion p).toLinearMap (S.closedEmbedding.1.2 p)

def omega (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M) (p : N) :
    LinearMap.BilinForm ℝ E := asBilinear (E := E) (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (S.inclusion p))

omit [FiniteDimensional ℝ F] in
theorem omega_apply (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (p : N) (u v : E) : omega S w p u v=Form.eval₂ w.form (S.inclusion p) u v :=
  asBilinear_apply (E := E) (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (S.inclusion p)) u v

omit [FiniteDimensional ℝ F] in
theorem omega_skew (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (p : N) (u v : E) : omega S w p u v= -omega S w p v u := by
  rw [omega_apply,omega_apply]
  exact twoForm_swap (E := E) (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (S.inclusion p)) u v

omit [FiniteDimensional ℝ F] in
theorem omega_bijective (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (p : N) : Function.Bijective (omega S w p) := by
  apply (nondegenerate_iff_bijective (omega_skew S w p)).mp
  constructor
  · intro u hu
    apply w.isSymplectic.2.2 (S.inclusion p) u
    intro v
    rw [← omega_apply]
    exact hu v
  · intro v hv
    apply w.isSymplectic.2.2 (S.inclusion p) v
    intro u
    rw [← omega_apply,omega_skew,hv u,neg_zero]

omit [FiniteDimensional ℝ F] in
theorem tangentImage_lagrangian (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (p : N) :
    CannasHarness.Linear.IsLagrangian (omega S w p) (tangentImage S p) := by
  apply (isLagrangian_iff_isIsotropic_finrank (omega_skew S w p) (omega_bijective S w p)).mpr
  constructor
  · rintro x ⟨a,rfl⟩ y ⟨b,rfl⟩
    have h := congrArg (fun A : Form F N 2 => A p ![a,b]) hLag.1
    change omega S w p (mfderiv IF IE S.inclusion p a) (mfderiv IF IE S.inclusion p b)=0
    rw [omega_apply]
    have he : (fun j : Fin 2 => mfderiv IF IE S.inclusion p ((![a,b] : Fin 2 → F) j))=
        ![mfderiv IF IE S.inclusion p a,mfderiv IF IE S.inclusion p b] := by
      funext j
      fin_cases j <;> rfl
    change w.form (S.inclusion p) (fun j => mfderiv IF IE S.inclusion p ((![a,b] : Fin 2 → F) j))=0 at h
    rw [he] at h
    exact h
  · have hd : Module.finrank ℝ (tangentImage S p)=Module.finrank ℝ F :=
      LinearMap.finrank_range_of_inj (S.closedEmbedding.1.2 p)
    rw [hd]
    exact hLag.2

/-- The literal quotient normal-space map is canonical and contains no metric. -/
def quotientCotangent (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (p : N) :
    (E ⧸ tangentImage S p) ≃ₗ[ℝ] CotangentFiber F N p :=
  ((quotientPairing (omega S w p) (tangentImage S p) (omega_bijective S w p)
    (tangentImage_lagrangian S w hLag p)).trans (tangentEquiv S p).dualMap).trans
      LinearMap.toContinuousLinearMap

theorem quotientCotangent_mk (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (p : N) (v : E) (u : F) :
    quotientCotangent S w hLag p (Submodule.Quotient.mk v) u=
      Form.eval₂ w.form (S.inclusion p) v (mfderiv IF IE S.inclusion p u) := by
  change quotientPairing (omega S w p) (tangentImage S p) (omega_bijective S w p)
    (tangentImage_lagrangian S w hLag p) (Submodule.Quotient.mk v) (tangentEquiv S p u)=_
  rw [quotientPairing_mk]
  exact omega_apply S w p v (mfderiv IF IE S.inclusion p u)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem normal_eq_orthogonal (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p : N) :
    orthogonalNormalFiber S g p=
      (show LinearMap.BilinForm ℝ E from (g.metric (S.inclusion p)).bilinear).orthogonal
        (tangentImage S p) := by
  ext v
  constructor
  · intro hv u hu
    obtain ⟨a,rfl⟩ := hu
    change (g.metric (S.inclusion p)).bilinear _ v=0
    rw [(g.metric (S.inclusion p)).symmetric]
    exact hv a
  · intro hv a
    change (g.metric (S.inclusion p)).bilinear v (mfderiv IF IE S.inclusion p a)=0
    rw [(g.metric (S.inclusion p)).symmetric]
    exact hv _ ⟨a,rfl⟩

/-- The chosen metric supplies representatives of the ACTUAL quotient. -/
def quotientNormal (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p : N) :
    (E ⧸ tangentImage S p) ≃ₗ[ℝ] orthogonalNormalFiber S g p :=
  (Submodule.quotientEquivOfIsCompl (tangentImage S p)
    ((show LinearMap.BilinForm ℝ E from (g.metric (S.inclusion p)).bilinear).orthogonal (tangentImage S p))
    (metric_complement (V := E) (show LinearMap.BilinForm ℝ E from (g.metric (S.inclusion p)).bilinear)
      ⟨(g.metric (S.inclusion p)).symmetric⟩ (g.metric (S.inclusion p)).positive
      (tangentImage S p))).trans
        (LinearEquiv.ofEq _ _ (normal_eq_orthogonal S g p).symm)

omit [FiniteDimensional ℝ F] in
theorem quotientNormal_symm (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p : N) (v : orthogonalNormalFiber S g p) :
    (quotientNormal S g p).symm v=Submodule.Quotient.mk v.1 := rfl

/-- Actual metric-normal/cotangent pairing, with inverse constructed by
the canonical quotient and the proved positive-metric splitting. -/
def normalCotangent (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (p : N) :
    orthogonalNormalFiber S g p ≃ₗ[ℝ] CotangentFiber F N p :=
  (quotientNormal S g p).symm.trans (quotientCotangent S w hLag p)

theorem normalCotangent_apply (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (p : N) (v : orthogonalNormalFiber S g p) (u : F) :
    normalCotangent S g w hLag p v u=
      Form.eval₂ w.form (S.inclusion p) v.1 (mfderiv IF IE S.inclusion p u) := by
  change quotientCotangent S w hLag p ((quotientNormal S g p).symm v) u=_
  rw [quotientNormal_symm,quotientCotangent_mk]

theorem normalCotangent_quotient (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (p : N) (q : E ⧸ tangentImage S p) :
    normalCotangent S g w hLag p (quotientNormal S g p q)=quotientCotangent S w hLag p q := by
  change quotientCotangent S w hLag p ((quotientNormal S g p).symm ((quotientNormal S g p) q))=_
  rw [LinearEquiv.symm_apply_apply]

theorem normalCotangent_inverse_pairing (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (p : N) (ξ : CotangentFiber F N p) (u : F) :
    Form.eval₂ w.form (S.inclusion p) ((normalCotangent S g w hLag p).symm ξ).1
      (mfderiv IF IE S.inclusion p u)=ξ u := by
  rw [← normalCotangent_apply S g w hLag p ((normalCotangent S g w hLag p).symm ξ) u]
  exact congrArg (fun a : CotangentFiber F N p => a u) ((normalCotangent S g w hLag p).apply_symm_apply ξ)

theorem normalCotangent_inverse_unique (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (p : N) (ξ : CotangentFiber F N p)
    (v : orthogonalNormalFiber S g p)
    (hv : ∀ u : F, Form.eval₂ w.form (S.inclusion p) v.1 (mfderiv IF IE S.inclusion p u)=ξ u) :
    v=(normalCotangent S g w hLag p).symm ξ := by
  apply (normalCotangent S g w hLag p).injective
  rw [LinearEquiv.apply_symm_apply]
  ext u
  exact (normalCotangent_apply S g w hLag p v u).trans (hv u)

#print axioms tangentImage_lagrangian
#print axioms quotientCotangent_mk
#print axioms normal_eq_orthogonal
#print axioms normalCotangent_apply
#print axioms normalCotangent_quotient
#print axioms normalCotangent_inverse_pairing
#print axioms normalCotangent_inverse_unique
end CannasHarness.Smooth.Ch09NativeNormalFiber
