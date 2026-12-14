import CannasHarness.Chapter30MarkedActualTwoPullback

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 520000

noncomputable section
namespace Cannas.ActualCoisotropicAffine.RawNaturality
open Set
open scoped ContDiff

private abbrev Q := ℝ × (ℝ × ℝ)
private abbrev Cov := Q →L[ℝ] ℝ
private abbrev Two := Q [⋀^Fin 2]→L[ℝ] ℝ
private def dx : Cov := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def yz : Q →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
private def dy : Cov := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp yz
private def dz : Cov := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp yz

private def area : Two := markedExteriorOne (fun p : Q => p.1 • dy) 0

private theorem area_apply (u v : Q) : area ![u,v] = u.1*v.2.1-v.1*u.2.1 := by
  have hD : HasFDerivAt (fun p : Q => p.1 • dy) (dx.smulRight dy) (0:Q) :=
    dx.hasFDerivAt.smul_const dy
  rw [area,markedExteriorOne_on_slots hD,markedOneDerivativePair_apply]
  rfl

private def originalB (p : Q) : Two := p.2.2 • area

private theorem bSmooth : ContDiff ℝ ∞ originalB :=
  (dz.contDiff).smul contDiff_const

private theorem bD (p : Q) : HasFDerivAt originalB (dz.smulRight area) p :=
  dz.hasFDerivAt.smul_const area

private def actualF (p : Q) : Q := (p.1*(1+p.2.1),p.2)

private theorem fSmooth : ContDiff ℝ ∞ actualF := by
  have hx : ContDiff ℝ ∞ (fun q : Q => q.1) := contDiff_fst
  have hy : ContDiff ℝ ∞ (fun q : Q => q.2.1) := contDiff_snd.fst
  exact (hx.mul (contDiff_const.add hy)).prodMk contDiff_snd

private theorem fD (p : Q) :
    HasFDerivAt actualF (((p.1 • dy + (1+p.2.1) • dx)).prod yz) p := by
  have hx : HasFDerivAt (fun q : Q => q.1) dx p := dx.hasFDerivAt
  have hy : HasFDerivAt (fun q : Q => q.2.1) dy p := dy.hasFDerivAt
  have hs : HasFDerivAt (fun q : Q => q.2) yz p := yz.hasFDerivAt
  exact (hx.mul (hy.const_add 1)).prodMk hs

-- Genuinely nonclosed original field z dx∧dy. The nonlinear
-- mixed derivative of f is present; the transported dB is nonzero.
example : markedExteriorTwo (markedTwoPullback actualF originalB) ((2,(1,1)) : Q)
    ![(1,(0,0)),(0,(1,0)),(0,(1,1))] = (2 : ℝ) := by
  let p : Q := (2,(1,1))
  let u : Q := (1,(0,0))
  let v : Q := (0,(1,0))
  let w : Q := (0,(1,1))
  change markedExteriorTwo (markedTwoPullback actualF originalB) p ![u,v,w] = _
  rw [markedTwoPullback_exterior_naturalOn (U := univ) (V := univ)
    isOpen_univ isOpen_univ fSmooth.contDiffOn bSmooth.contDiffOn
    (mapsTo_univ _ _) (mem_univ p)]
  change markedExteriorTwo originalB (actualF p) (fderiv ℝ actualF p ∘ ![u,v,w]) = _
  have hvec : (fderiv ℝ actualF p ∘ ![u,v,w]) =
      ![((2,(0,0)) : Q),((2,(1,0)) : Q),((2,(1,1)) : Q)] := by
    rw [(fD p).fderiv]
    funext i
    fin_cases i
    · change ((2:ℝ)*0 + (1+1)*1,((0:ℝ),(0:ℝ))) = (2,(0,0))
      norm_num
    · change ((2:ℝ)*1 + (1+1)*0,((1:ℝ),(0:ℝ))) = (2,(1,0))
      norm_num
    · change ((2:ℝ)*1 + (1+1)*0,((1:ℝ),(1:ℝ))) = (2,(1,1))
      norm_num
  rw [hvec,markedExteriorTwo_on_slots₃,(bD (actualF p)).fderiv]
  change (0 : ℝ) * area ![((2,(1,0)) : Q),((2,(1,1)) : Q)] -
    0 * area ![((2,(0,0)) : Q),((2,(1,1)) : Q)] +
    1 * area ![((2,(0,0)) : Q),((2,(1,0)) : Q)] = 2
  rw [area_apply,area_apply,area_apply]
  norm_num

#print axioms markedTwoPullback_slots
#print axioms markedTwoPullback_smoothOn
#print axioms markedTwoPullback_spatial_jet
#print axioms markedExteriorTwo_on_slots₃
#print axioms markedTwoPullback_exterior_naturalOn
#print axioms markedTwoPullback_closedOn

end Cannas.ActualCoisotropicAffine.RawNaturality
