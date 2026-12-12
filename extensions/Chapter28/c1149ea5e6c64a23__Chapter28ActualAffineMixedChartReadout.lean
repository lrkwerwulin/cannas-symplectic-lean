import CannasHarness.Chapter28ActualMixedOrbitCenterSaturation
import Mathlib.Topology.OpenPartialHomeomorph.Composition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Topology BigOperators
namespace CannasHarness.Chapter28ActualAffineMixedChartReadout
open CannasHarness.Chapter28ActualMixedOrbitCenterSaturation

variable {G J K Y W V M : Type}
  [Fintype J] [Fintype K] [TopologicalSpace G] [TopologicalSpace M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (Φ:Y≃L[ℝ](J→ℝ)) (Ψ:W≃L[ℝ](K→ℂ))
variable (q : W→(V→L[ℝ]ℝ)) (f:J→V)

omit [Fintype J] in
/-- The actual free components of the quadratic part of the model
moment. They need not vanish on the original free Lie directions. -/
def actualAffineFreeCorrection (w:W) (j:J) : ℝ := q w (f j)

omit [Fintype J] [NormedSpace ℝ W] in
theorem actualAffineFreeCorrection_continuous (hQ:Continuous q) :
    Continuous (actualAffineFreeCorrection q f) :=
  continuous_pi (fun j↦(ContinuousLinearMap.apply ℝ ℝ (f j)).continuous.comp hQ)

variable (hQ:Continuous q)
include hQ in
/-- True two-sided homeomorphism with nonlinear free-momentum shear.
The complex coordinates and the angular block are unchanged by the
momentum correction, even where some weight coordinates vanish. -/
def actualAffineSignedCoordinateChange : SignedCell G J K ≃ₜ (G×(Y×W)) where
  toFun z :=
    let w := Ψ.symm z.2.2
    (z.1,Φ.symm (z.2.1-actualAffineFreeCorrection q f w),w)
  invFun z := (z.1,Φ z.2.1+actualAffineFreeCorrection q f z.2.2,Ψ z.2.2)
  left_inv z := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    · simp
    · exact Ψ.apply_symm_apply _
  right_inv z := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rfl
    · simp
    · exact Ψ.symm_apply_apply _
  continuous_toFun := by
    let a : SignedCell G J K→W := fun z↦Ψ.symm z.2.2
    have ha : Continuous a := Ψ.symm.continuous.comp (continuous_snd.comp continuous_snd)
    have hcf : Continuous (actualAffineFreeCorrection q f ∘ a) :=
      (actualAffineFreeCorrection_continuous q f hQ).comp ha
    exact continuous_fst.prodMk ((Φ.symm.continuous.comp
      ((continuous_fst.comp continuous_snd).sub hcf)).prodMk ha)
  continuous_invFun :=
    continuous_fst.prodMk ((((Φ.continuous.comp (continuous_fst.comp continuous_snd)).add
      ((actualAffineFreeCorrection_continuous q f hQ).comp
        (continuous_snd.comp continuous_snd)))).prodMk
      (Ψ.continuous.comp (continuous_snd.comp continuous_snd)))

variable (C:OpenPartialHomeomorph (G×(Y×W)) M)
include hQ in
/-- Restrict the real original chart via the actual shear, without
adding points to the original image or changing its topology. -/
def actualAffineSignedChart : OpenPartialHomeomorph (SignedCell G J K) M :=
  (actualAffineSignedCoordinateChange (G:=G) Φ Ψ q f hQ).transOpenPartialHomeomorph C

omit [Fintype J] [Fintype K] in
include hQ in
theorem actualAffineSignedChart_target :
    (actualAffineSignedChart Φ Ψ q f hQ C).target=C.target := rfl

omit [Fintype J] [Fintype K] in
include hQ in
theorem actualAffineSignedChart_axis
    (h0:q 0=0) (g:G) :
    (actualAffineSignedCoordinateChange Φ Ψ q f hQ)
      (actualCenterAxis (J:=J) (K:=K) g)=(g,0,0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rfl
  · change Φ.symm (0-actualAffineFreeCorrection q f (Ψ.symm 0))=0
    have hcz : actualAffineFreeCorrection q f 0=0 := by
      funext j
      change q 0 (f j)=0
      rw [h0,zero_apply]
    rw [map_zero,hcz,sub_zero,map_zero]
  · exact map_zero Ψ.symm

variable (μ : M→(V→L[ℝ]ℝ)) (p:M) (b:G→M) (L:Y→L[ℝ](V→L[ℝ]ℝ))
variable (u:(K→ℤ)→V) (γ:ℝ)

omit [Fintype J] in
include hQ in
/-- Convert the *actual* original additive linear+quadratic moment
formula to the exact mixed signed chart hypotheses. The shear
cancels the quadratic terms on free directions and preserves them
on every integral active weight direction. -/
theorem actualAffineSignedChart_readout
    (h0:q 0=0) (hSource:∀g:G,(g,0,0)∈C.source)
    (hCenter:∀g:G,C (g,0,0)=b g)
    (hM:∀ z∈C.source,μ (C z)-μ p=L z.2.1+q z.2.2)
    (hLf:∀ y:Y,∀j:J,L y (f j)=Φ y j)
    (hLu:∀ y:Y,∀a:K→ℤ,L y (u a)=0)
    (hQu:∀ w:W,∀a:K→ℤ,q w (u a)=-(γ*∑i:K,(a i:ℝ)*Complex.normSq (Ψ w i))) :
    let E := actualAffineSignedChart Φ Ψ q f hQ C
    (∀g:G,actualCenterAxis (J:=J) (K:=K) g∈E.source) ∧
    (∀g:G,E (actualCenterAxis (J:=J) (K:=K) g)=b g) ∧
    (∀ z∈E.source,∀j:J,μ (E z) (f j)-μ p (f j)=z.2.1 j) ∧
    (∀ z∈E.source,∀a:K→ℤ,μ (E z) (u a)-μ p (u a)=
      -(γ*∑i:K,(a i:ℝ)*Complex.normSq (z.2.2 i))) := by
  let T := actualAffineSignedCoordinateChange (G:=G) Φ Ψ q f hQ
  let E := actualAffineSignedChart Φ Ψ q f hQ C
  have hAx (g:G):T (actualCenterAxis (J:=J) (K:=K) g)=(g,0,0) :=
    actualAffineSignedChart_axis Φ Ψ q f hQ h0 g
  have hd (z:SignedCell G J K) (hz:z∈E.source) : μ (E z)-μ p=L (T z).2.1+q (T z).2.2 :=
    hM (T z) hz
  refine ⟨?_,?_,?_,?_⟩
  · intro g
    change T (actualCenterAxis g)∈C.source
    rw [hAx]
    exact hSource g
  · intro g
    change C (T (actualCenterAxis g))=b g
    rw [hAx]
    exact hCenter g
  · intro z hz j
    have he := congrArg (fun M:V→L[ℝ]ℝ↦M (f j)) (hd z hz)
    simp only [sub_apply,add_apply,hLf] at he
    change μ (E z) (f j)-μ p (f j)=
      Φ (Φ.symm (z.2.1-actualAffineFreeCorrection q f (Ψ.symm z.2.2))) j+
        q (Ψ.symm z.2.2) (f j) at he
    rw [Φ.apply_symm_apply] at he
    change μ (E z) (f j)-μ p (f j)=
      z.2.1 j-q (Ψ.symm z.2.2) (f j)+q (Ψ.symm z.2.2) (f j) at he
    rwa [sub_add_cancel] at he
  · intro z hz a
    have he := congrArg (fun M:V→L[ℝ]ℝ↦M (u a)) (hd z hz)
    simp only [sub_apply,add_apply,hLu,zero_add,hQu] at he
    change μ (E z) (u a)-μ p (u a)=-(γ*∑i:K,(a i:ℝ)*Complex.normSq (Ψ (Ψ.symm z.2.2) i)) at he
    rwa [Ψ.apply_symm_apply] at he

end CannasHarness.Chapter28ActualAffineMixedChartReadout

