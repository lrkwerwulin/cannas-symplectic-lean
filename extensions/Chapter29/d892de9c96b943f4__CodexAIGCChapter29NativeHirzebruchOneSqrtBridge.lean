import CannasHarness.CodexAIGCChapter29NativeHirzebruchOneChartBasis

/-! Exact bridge from normalized sphere pivots to the independently
defined incidence coordinates. The base pivot is a positive real
number λ=(1+|w|²)^(-1/2); the fiber ratio is multiplied by λ at the
z-pivot and divided by λ at the xᵢ-pivot. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open Set Topology
open scoped Manifold ContDiff
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology

def hirzOnePivotScale (i : Fin 2) (u : HopfAffine 1) : ℝ :=
  ‖realifyHopfCoords 1 (hopfAffineHom 1 i u)‖⁻¹

theorem hirzOnePivotScale_pos (i : Fin 2) (u : HopfAffine 1) :
    0 < hirzOnePivotScale i u :=
  inv_pos.mpr (norm_pos_iff.mpr (realifyHopfCoords_ne_zero 1 (hopfAffineRaw 1 i u)))

theorem hirzOnePivotScale_section (i : Fin 2) (u : HopfAffine 1) :
    complexCoordinates 1 (hopfAffineSection 1 i u).val =
      (hirzOnePivotScale i u : ℂ) • hopfAffineHom 1 i u :=
  normalizeHopfRaw_complexCoords 1 (hopfAffineRaw 1 i u)

/-- In either base pivot, the selected normalized coordinate really
is the reciprocal of the positive square root. -/
theorem hirzOnePivotScale_sqrt (i : Fin 2) (u : HopfAffine 1) :
    hirzOnePivotScale i u = (Real.sqrt (1 + Complex.normSq (u 0)))⁻¹ := by
  let a := hirzOnePivotScale i u
  let v := hopfAffineSection 1 i u
  have h := hopfUnitNormSq v
  change Complex.normSq (complexCoordinates 1 v.val 0) +
    Complex.normSq (complexCoordinates 1 v.val 1) = 1 at h
  rw [hirzOnePivotScale_section] at h
  change Complex.normSq ((a:ℂ)*hopfAffineHom 1 i u 0) +
    Complex.normSq ((a:ℂ)*hopfAffineHom 1 i u 1) = 1 at h
  rw [Complex.normSq_mul,Complex.normSq_mul,← mul_add,Complex.normSq_ofReal] at h
  have hu : Complex.normSq (hopfAffineHom 1 i u 0) +
      Complex.normSq (hopfAffineHom 1 i u 1) = 1 + Complex.normSq (u 0) := by
    fin_cases i
    · change Complex.normSq (hopfAffineHom 1 0 u 0) +
        Complex.normSq (hopfAffineHom 1 0 u 1) = _
      rw [hirzOneAffineHom_zero_zero,hirzOneAffineHom_zero_one,Complex.normSq_one]
    · change Complex.normSq (hopfAffineHom 1 1 u 0) +
        Complex.normSq (hopfAffineHom 1 1 u 1) = _
      rw [hirzOneAffineHom_one_zero,hirzOneAffineHom_one_one,Complex.normSq_one,add_comm]
  rw [hu,← pow_two] at h
  let t := Real.sqrt (1 + Complex.normSq (u 0))
  have hpos : 0 < 1 + Complex.normSq (u 0) := by linarith [Complex.normSq_nonneg (u 0)]
  have ht : 0 < t := Real.sqrt_pos.mpr hpos
  have htSq : t^2 = 1 + Complex.normSq (u 0) := Real.sq_sqrt hpos.le
  have hsq : (a*t)^2 = 1 := by rw [mul_pow,htSq,h]
  have hmul : a*t = 1 := by
    nlinarith only [hsq,mul_nonneg (hirzOnePivotScale_pos i u).le ht.le]
  change a = t⁻¹
  simpa only [one_div] using (eq_div_iff ht.ne').2 hmul

theorem hirzOnePivotScale_contDiff (i : Fin 2) : ContDiff ℝ ∞ (hirzOnePivotScale i) := by
  apply contDiff_iff_contDiffAt.2
  intro u
  let f := fun z : HopfAffine 1 ↦ realifyHopfCoords 1 (hopfAffineHom 1 i z)
  have hf : ContDiff ℝ ∞ f :=
    (realifyHopfCoordsCLM 1).contDiff.comp (hopfAffineHom_contDiff 1 i)
  have hn : f u ≠ 0 := realifyHopfCoords_ne_zero 1 (hopfAffineRaw 1 i u)
  exact ((contDiffAt_norm ℝ hn).comp u hf.contDiffAt).inv (norm_ne_zero_iff.mpr hn)

def hirzOnePivotFactor (i j : Fin 2) (u : HopfAffine 1) : ℂ :=
  if j = 0 then (hirzOnePivotScale i u : ℂ) else (hirzOnePivotScale i u : ℂ)⁻¹

theorem hirzOnePivotFactor_ne_zero (i j : Fin 2) (u : HopfAffine 1) :
    hirzOnePivotFactor i j u ≠ 0 := by
  have h : (hirzOnePivotScale i u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hirzOnePivotScale_pos i u).ne'
  by_cases hj : j = 0
  · simpa [hirzOnePivotFactor,hj] using h
  · simpa [hirzOnePivotFactor,hj] using inv_ne_zero h

theorem hirzOnePivotFactor_contDiff (i j : Fin 2) : ContDiff ℝ ∞ (hirzOnePivotFactor i j) := by
  have h : ContDiff ℝ ∞ (fun u ↦ (hirzOnePivotScale i u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hirzOnePivotScale_contDiff i)
  by_cases hj : j = 0
  · rw [show hirzOnePivotFactor i j = (fun u ↦ (hirzOnePivotScale i u : ℂ)) from
      funext fun u ↦ if_pos hj]
    exact h
  · rw [show hirzOnePivotFactor i j = (fun u ↦ (hirzOnePivotScale i u : ℂ)⁻¹) from
      funext fun u ↦ if_neg hj]
    exact h.inv (fun u ↦ Complex.ofReal_ne_zero.mpr (hirzOnePivotScale_pos i u).ne')

def hirzOnePivotBridge (i j : Fin 2) : HirzPivotParams ≃ HirzPivotParams where
  toFun u := (u.1,hirzOnePivotFactor i j u.1 • u.2)
  invFun u := (u.1,(hirzOnePivotFactor i j u.1)⁻¹ • u.2)
  left_inv u := Prod.ext rfl (by
    change (hirzOnePivotFactor i j u.1)⁻¹ • (hirzOnePivotFactor i j u.1 • u.2) = _
    rw [smul_smul,inv_mul_cancel₀ (hirzOnePivotFactor_ne_zero i j u.1),one_smul])
  right_inv u := Prod.ext rfl (by
    change hirzOnePivotFactor i j u.1 • ((hirzOnePivotFactor i j u.1)⁻¹ • u.2) = _
    rw [smul_smul,mul_inv_cancel₀ (hirzOnePivotFactor_ne_zero i j u.1),one_smul])

theorem hirzOnePivotBridge_contDiff (i j : Fin 2) : ContDiff ℝ ∞ (hirzOnePivotBridge i j) := by
  have h : ContDiff ℝ ∞ (fun u : HirzPivotParams ↦ hirzOnePivotFactor i j u.1) :=
    (hirzOnePivotFactor_contDiff i j).comp contDiff_fst
  exact contDiff_fst.prodMk (contDiff_pi.mpr (fun k ↦
    h.mul ((contDiff_pi.mp (contDiff_id : ContDiff ℝ ∞ (id : HopfAffine 1 → HopfAffine 1)) k).comp contDiff_snd)))

theorem hirzOnePivotBridge_symm_contDiff (i j : Fin 2) :
    ContDiff ℝ ∞ (hirzOnePivotBridge i j).symm := by
  have h : ContDiff ℝ ∞ (fun u : HirzPivotParams ↦ (hirzOnePivotFactor i j u.1)⁻¹) :=
    ((hirzOnePivotFactor_contDiff i j).inv (hirzOnePivotFactor_ne_zero i j)).comp contDiff_fst
  exact contDiff_fst.prodMk (contDiff_pi.mpr (fun k ↦
    h.mul ((contDiff_pi.mp (contDiff_id : ContDiff ℝ ∞ (id : HopfAffine 1 → HopfAffine 1)) k).comp contDiff_snd)))

private theorem hirzOnePivotBridge_fiber (i j : Fin 2) (u : HirzPivotParams) :
    let b := hopfAffineHom 1 j u.2
    let c := hopfAffineHom 1 j (hirzOnePivotBridge i j u).2
    let a : ℂ := hirzOnePivotScale i u.1
    ∃ d : ℂ, a*b 1 = d*c 1 ∧ b 0 = d*c 0 := by
  let a : ℂ := hirzOnePivotScale i u.1
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (hirzOnePivotScale_pos i u.1).ne'
  fin_cases j
  · refine ⟨1,?_,?_⟩
    · change a*hopfAffineHom 1 0 u.2 1 = 1*hopfAffineHom 1 0 (a • u.2) 1
      rw [hirzOneAffineHom_zero_one,hirzOneAffineHom_zero_one,one_mul]
      rfl
    · change hopfAffineHom 1 0 u.2 0 = 1*hopfAffineHom 1 0 (a • u.2) 0
      rw [hirzOneAffineHom_zero_zero,hirzOneAffineHom_zero_zero,mul_one]
  · refine ⟨a,?_,?_⟩
    · change a*hopfAffineHom 1 1 u.2 1 = a*hopfAffineHom 1 1 (a⁻¹ • u.2) 1
      rw [hirzOneAffineHom_one_one,hirzOneAffineHom_one_one]
    · change hopfAffineHom 1 1 u.2 0 = a*hopfAffineHom 1 1 (a⁻¹ • u.2) 0
      rw [hirzOneAffineHom_one_zero,hirzOneAffineHom_one_zero]
      change u.2 0 = a*(a⁻¹*u.2 0)
      rw [← mul_assoc,mul_inv_cancel₀ ha,one_mul]

/-- The genuine quotient-to-incidence map expressed in the two actual
pivot parametrizations. Both direction coordinate changes are smooth. -/
theorem hirzOneIncidenceHomeomorph_pivotBridge (i j : Fin 2) (u : HirzPivotParams) :
    hirzOneIncidenceHomeomorph (hirzPivotClass 1 i j u) =
      hirzBlowupParam i j (hirzOnePivotBridge i j u) := by
  change hirzOneIncidenceHomeomorph (Quotient.mk (hirzOrbitRel 1) (hirzPivotLevel 1 i j u)) = _
  rw [hirzOneIncidenceHomeomorph_class]
  change hirzOneSphereToIncidence ((hirzLevelSpheresHomeomorph 1)
    ((hirzLevelSpheresHomeomorph 1).symm (hopfAffineSection 1 j u.2,hopfAffineSection 1 i u.1))) = _
  rw [Homeomorph.apply_symm_apply]
  let v := hopfAffineSection 1 i u.1
  let s := hopfAffineSection 1 j u.2
  let A := hopfAffineHom 1 i u.1
  let B := hopfAffineHom 1 j u.2
  let C := hopfAffineHom 1 j (hirzOnePivotBridge i j u).2
  let a : ℂ := hirzOnePivotScale i u.1
  let b : ℂ := hirzOnePivotScale j u.2
  obtain ⟨d,h₁,h₀⟩ := hirzOnePivotBridge_fiber i j u
  have h₁' : a*B 1 = d*C 1 := h₁
  have h₀' : B 0 = d*C 0 := h₀
  have s₀ : hopfCoord0 s = b*B 0 := congrFun (hirzOnePivotScale_section j u.2) (0 : Fin 2)
  have s₁ : hopfCoord1 s = b*B 1 := congrFun (hirzOnePivotScale_section j u.2) (1 : Fin 2)
  have v₀ : hopfCoord0 v = a*A 0 := congrFun (hirzOnePivotScale_section i u.1) (0 : Fin 2)
  have v₁ : hopfCoord1 v = a*A 1 := congrFun (hirzOnePivotScale_section i u.1) (1 : Fin 2)
  apply Subtype.ext
  apply Prod.ext
  · change Projectivization.mk ℂ (hirzOneTriple (s,v)) _ =
      Projectivization.mk ℂ (hirzBlowupTriple A C) _
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    refine ⟨b*d,funext ?_⟩
    intro k
    fin_cases k
    · change (b*d)*(C 1*A 0) = hopfCoord1 s*hopfCoord0 v
      rw [s₁,v₀]
      calc
        _ = b*(d*C 1)*A 0 := by ring
        _ = _ := by rw [← h₁']; ring
    · change (b*d)*(C 1*A 1) = hopfCoord1 s*hopfCoord1 v
      rw [s₁,v₁]
      calc
        _ = b*(d*C 1)*A 1 := by ring
        _ = _ := by rw [← h₁']; ring
    · change (b*d)*C 0 = hopfCoord0 s
      rw [s₀,h₀']; ring
  · exact hopfAffineSection_projects 1 i u.1

end CannasHarness.Delzant.Ch29Hirzebruch
