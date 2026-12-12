import CannasHarness.Chapter11ViterboActualExactMinimizingGraph
import CannasHarness.Chapter11ViterboActualLinkQuadraticBounds
import CannasHarness.Chapter11ViterboActualLinkingSpectralWindow
import CannasHarness.Chapter11ViterboActualNativeSpectralSignBounds
import CannasHarness.Chapter11ViterboActualReducedLocalQuadratic
import CannasHarness.Chapter11ViterboActualCylindricalMinimax

/-! The actual standard periodic L² dual action of a globally
quadratic-below, locally flat Hamiltonian has a strictly positive
critical value whenever its actual Palais–Smale property holds.
The choice of harmonic direction, both sign regions, the
finite-dimensional reduction and the linking disk are proved. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 600000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

namespace CannasHarness.Smooth.Ch11ViterboActualLinkedPositiveCritical
open Ch11ViterboActualExactMinimizingGraph Ch11ViterboActualLinkQuadraticBounds
open Ch11ViterboActualSpectralLinkSplit Ch11ViterboActualLinkingSpectralWindow
open Ch11ViterboActualNativeSpectralSignBounds Ch11ViterboActualReducedLocalQuadratic
open Ch11ViterboActualCylindricalMinimax Ch11ViterboActualReducedLipschitzPS
open Ch11ViterboActualNativeFiniteDimensionalReduction Ch11ViterboActualNativeComplementMinimizer
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboPositiveSpectralSplit Ch11ViterboPositiveSpectralComplementBound
open Ch11ViterboActualNativePositiveSpectralSplit Ch11ViterboActualNativeDualAction
open Ch11ViterboActualLpCompactSymmetric Ch11ViterboActualFenchelConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

theorem actual_viterbo_locally_flat_native_dual_positive_critical
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hK : L<k) (T : ℝ) (hT : 0<T)
    (hn : ∀a : ℤ,(a:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (hL : LipschitzWith L p)
    (s C : ℝ) (hs : (2*Real.pi)/T<2*s) (hLow : ∀x,s*‖x‖^2-C≤H x) (h0 : ∀x,0≤H x)
    {r₀ : ℝ} (hr₀ : 0<r₀) (hFlat : ∀x,‖x‖≤r₀→H x=0 ∧ p x=0)
    (v : E) (hv : v≠0)
    (hPS : ActualViterboFrechetPS
      (actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H))) :
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H)
    ∃ u : ActualViterboLpForcing E T,fderiv ℝ Ψ u=0 ∧ 0<Ψ u := by
  let X := ActualViterboLpForcing E T
  letI := actualViterboNativeLpInnerProductSpace (E:=E) T
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT.le
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H)
  let ell := ((k:ℝ)+(2*Real.pi)/T)⁻¹
  let B := 1/(k:ℝ)
  let A := 1/((k:ℝ)+2*s)
  have hk : 0<(k:ℝ) := (NNReal.coe_nonneg L).trans_lt (NNReal.coe_lt_coe.mpr hK)
  have hFreq : 0<(2*Real.pi)/T := div_pos (mul_pos (by norm_num) Real.pi_pos) hT
  have hA : 0<(k:ℝ)+2*s := add_pos hk (hFreq.trans hs)
  have hEll : 0<ell := inv_pos.mpr (add_pos hk hFreq)
  obtain ⟨u,hu,hKu,hAE,hEB⟩ := actual_viterbo_first_positive_mode_in_linking_window
    J hJ (k:ℝ) T hk hT hn s hs v hv
  have hPSK : IsCompactOperator K := actual_viterbo_Lp_endomorphism_compact J (k:ℝ) T hT.le
  have hS : K.IsSymmetric := actual_viterbo_Lp_compact_endomorphism_pairing_symmetric J hJ hJi (k:ℝ) T hT.le hn
  have hb : 0<1/((k:ℝ)+(L:ℝ)) := one_div_pos.mpr (add_pos_of_pos_of_nonneg hk (NNReal.coe_nonneg _))
  let ε := min (ell/2) (1/((k:ℝ)+(L:ℝ))/2)
  have hε : 0<ε := lt_min (half_pos hEll) (half_pos hb)
  have hεell : ε<ell := (min_le_left _ _).trans_lt (half_lt_self hEll)
  have hεc : ε<1/((k:ℝ)+(L:ℝ)) := (min_le_right _ _).trans_lt (half_lt_self hb)
  obtain ⟨d,hde,hdb,hgap⟩ := viterbo_compact_symmetric_chooses_link_spectral_gap K hPSK hS hε hεell hEB
  let G := viterboPositiveSpectralSpace K ε
  let V := viterboPositiveSpectralSpace K d
  let W := actualViterboLpSpectralComplement T G
  let U : Submodule ℝ G := V.comap G.subtype
  have hVG : V≤G := viterbo_spectral_span_antitone_threshold K (hεell.le.trans hde)
  obtain ⟨e,hEN,hEK,hEG,hEV⟩ := viterbo_native_link_unit_vector K hS hεell hde u hu hKu
  let eG : G := ⟨e,hEG⟩
  have heG : eG∈Uᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    change ⟪(w:X),e⟫=0
    exact Submodule.inner_right_of_mem_orthogonal (K:=V) (show (w:X)∈V from hw) hEV
  obtain ⟨hG,m,hML,hPhi,hMinGap,hD,hCrit,_,_⟩ :=
    actual_viterbo_native_fenchel_finite_dimensional_reduction J hJ hJi hK T hT.le hn H p hH hL hε hεc
  letI : FiniteDimensional ℝ G := hG
  letI : CompleteSpace G := G.closed_of_finiteDimensional.completeSpace_coe
  letI : CompleteSpace U := U.closed_of_finiteDimensional.completeSpace_coe
  let j : G→X := fun g=>(g:X)+(m g:X)
  let Φ : G→ℝ := Ψ∘j
  have hMin (g : G) (w : W) : Ψ (j g)≤Ψ ((g:X)+(w:X)) := by
    exact (le_add_of_nonneg_right (mul_nonneg (actual_viterbo_complement_modulus_pos hεc).le
      (sq_nonneg ‖w-m g‖))).trans (hMinGap g w)
  have hBelow (g : G) : Φ g≤Ψ (g:X) := by
    change Ψ (j g)≤Ψ (g:X)
    simpa only [Submodule.coe_zero,add_zero] using hMin g 0
  obtain ⟨⟨D,hDL⟩,hPhiPS⟩ := actual_viterbo_transfer_lipschitz_ps_on_given_minimizing_graph
    J hJ hJi hK T hT.le hn H p hH hL hε m _ hML hMin hD hPS
  obtain ⟨η,hη,hNear⟩ := actual_viterbo_native_reduced_action_quadratic_in_flat_neighborhood
    J hJ hJi hK T hT.le hn H p hH hL hε hεc hr₀ hFlat m hMin
  let r := η/2
  let beta := (B-d)/2*r^2
  have hr : 0<r := half_pos hη
  have hbeta : 0<beta := mul_pos (half_pos (sub_pos.mpr hdb)) (sq_pos_of_pos hr)
  have hplus (g : G) (hg : g∈Uᗮ) (hN : ‖g‖=r) : beta≤Φ g := by
    have hvOrth : (g:X)∈Vᗮ := by
      apply (Submodule.mem_orthogonal _ _).mpr
      intro x hx
      let xG : G := ⟨x,hVG hx⟩
      have hxG : xG∈U := hx
      have hInner : ⟪xG,g⟫=0 := Submodule.inner_right_of_mem_orthogonal (K:=U) hxG hg
      exact hInner
    have hq := viterbo_positive_spectral_complement_quadratic_bound K hPSK hS (hEll.trans_le hde) hvOrth
    change actualViterboLpPairing T (K (g:X)) (g:X)≤d*‖g‖^2 at hq
    have hnEta : ‖g‖≤η := by rw [hN]; exact (half_lt_self hη).le
    have hval := (hNear g hnEta).2
    change Φ g= -(1/2:ℝ)*actualViterboLpPairing T (K (g:X)) (g:X)+(1/(2*(k:ℝ)))*‖g‖^2 at hval
    have heB : (1/(2*(k:ℝ)))=B/2 := by dsimp [B]; field_simp [hk.ne']
    rw [heB,hN] at hval
    rw [hN] at hq
    dsimp only [beta]
    linarith only [hval,hq,show (B-d)/2*r^2=B/2*r^2-1/2*(d*r^2) from by ring]
  have hLower (w : X) (hw : w∈V) :
      B*‖w‖^2≤actualViterboLpPairing T (K w) w :=
    viterbo_large_spectral_span_quadratic_lower K hS hgap hw
  have hBase (w : U) : Φ (w:G)≤0 :=
    (hBelow (w:G)).trans (actual_viterbo_native_dual_nonpositive_on_positive_spectrum_side
      J hK T hT.le H p hH hL h0 ((w:G):X) (hLower _ w.property))
  let c := (ell-A)/2
  have hc : 0<c := half_pos (sub_pos.mpr hAE)
  have hInv (w : X) (hw : w∈V) : K w∈V :=
    viterbo_positive_spectral_space_le_of_commute K d K.toLinearMap (fun _=>rfl) hw
  have hCap (w : U) (t : ℝ) : Φ ((w:G)+t•eG)≤C*T-c*‖(w:G)+t•eG‖^2 := by
    let g := (w:G)+t•eG
    let w' : V := ⟨((w:G):X),w.property⟩
    have hq := viterbo_link_mixed_quadratic_lower K V hInv hEV hEB.le hLower hEK w' t
    change ell*‖g‖^2≤actualViterboLpPairing T (K (g:X)) (g:X) at hq
    have hup := actual_viterbo_native_dual_spectral_upper J hK T hT.le H p hH hL s C hA hLow (g:X)
    change Ψ (g:X)≤ -(1/2:ℝ)*actualViterboLpPairing T (K (g:X)) (g:X)+C*T
      +(1/(2*((k:ℝ)+2*s)))*‖g‖^2 at hup
    have hCoef : (1/(2*((k:ℝ)+2*s)))=A/2 := by dsimp [A]; field_simp [hA.ne']
    rw [hCoef] at hup
    have hBlt := hBelow g
    change Φ g≤C*T-c*‖g‖^2
    have hcEq : c*‖g‖^2=1/2*(ell*‖g‖^2)-A/2*‖g‖^2 := by dsimp [c]; ring
    linarith only [hq,hup,hBlt,hcEq]
  obtain ⟨g,hg,hbG⟩ := actual_viterbo_negative_boundary_positive_sphere_critical U eG heG
    (show ‖eG‖=1 from hEN) Φ hPhi hDL hPhiPS hr hbeta hc (C*T) hBase hCap hplus
  exact ⟨j g,(hCrit g).mp hg,hbeta.trans_le hbG⟩

#print axioms actual_viterbo_locally_flat_native_dual_positive_critical
end CannasHarness.Smooth.Ch11ViterboActualLinkedPositiveCritical

