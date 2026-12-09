import CannasHarness.CodexAIGCChapter24FootballEuclideanProjection

/-! Cannas §24.5 PDF158:b005–b006 and PDF159:b001: an independent Euclidean
calculation on the actual positive-first gauge. This gives a smooth
residual-invariant bilinear field, not a completed quotient metric atlas. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Matrix

namespace CannasHarness.Smooth.Ch24Football
open CannasHarness.Smooth.Ch24WeightedCircle (circleRoots)

def footballGaugeDisk (l : ℕ) (C : ℝ) : Set ℂ :=
  {w | (l : ℝ) * Complex.normSq w < C}

private theorem normSq_contDiff : ContDiff ℝ ⊤ (fun z : ℂ => Complex.normSq z) := by
  simp_rw [Complex.normSq_apply]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem footballGaugeDisk_isOpen (l : ℕ) (C : ℝ) : IsOpen (footballGaugeDisk l C) :=
  isOpen_lt (continuous_const.mul Complex.continuous_normSq) continuous_const

theorem footballGaugeRadius_contDiffOn (k l : ℕ) (C : ℝ) (hk : 0 < k) :
    ContDiffOn ℝ ⊤ (footballGaugeRadius k l C) (footballGaugeDisk l C) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  unfold footballGaugeRadius
  exact (((contDiff_const.sub (contDiff_const.mul normSq_contDiff)).div_const _).contDiffOn).sqrt
    (fun w hw => (div_pos (sub_pos.mpr hw) hkR).ne')

def footballGaugeMatrix (k l : ℕ) (C : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  footballCartesianMatrix k l (footballGaugeRadius k l C w) w

theorem footballGaugeMatrix_contDiffOn (k l : ℕ) (C : ℝ) (hk : 0 < k) :
    ContDiffOn ℝ ⊤ (fun w i j => footballGaugeMatrix k l C w i j) (footballGaugeDisk l C) := by
  let S := footballGaugeDisk l C
  let ρ := footballGaugeRadius k l C
  let a := fun w => (l : ℝ)^2 / ((k : ℝ)^2 * (ρ w)^2)
  let B := fun w => footballB k l (ρ w) w
  let d := fun w => a w * (1+B w)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : ContDiffOn ℝ ⊤ a S :=
    contDiffOn_const.div (contDiffOn_const.mul ((footballGaugeRadius_contDiffOn k l C hk).pow 2))
      (fun w hw => mul_ne_zero (pow_ne_zero _ hkR.ne')
        (pow_ne_zero _ (footballGauge_on_level k l C w hk hw).1.ne'))
  have hB : ContDiffOn ℝ ⊤ B S :=
    (contDiffOn_const.add (ha.mul normSq_contDiff.contDiffOn)).inv
      (fun w _ => (footballA_positive k l (ρ w) w).ne')
  have hd : ContDiffOn ℝ ⊤ d S := ha.mul (contDiffOn_const.add hB)
  have hx : ContDiffOn ℝ ⊤ (fun w : ℂ => w.re) S := Complex.reCLM.contDiff.contDiffOn
  have hy : ContDiffOn ℝ ⊤ (fun w : ℂ => w.im) S := Complex.imCLM.contDiff.contDiffOn
  change ContDiffOn ℝ ⊤ (fun w i j => footballGaugeMatrix k l C w i j) S
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact hB.add (hd.mul (hx.pow 2))
  · exact (hd.mul hx).mul hy
  · exact (hd.mul hx).mul hy
  · exact hB.add (hd.mul (hy.pow 2))

private def gaugeHorizontal (k l : ℕ) (C : ℝ) (w u : ℂ) : ℂ × ℂ :=
  footballHorizontal k l (footballGauge k l C w)
    (footballGaugeLift k l (footballGaugeRadius k l C w) w u)

private theorem gaugeHorizontal_add (k l : ℕ) (C : ℝ) (w u v : ℂ) :
    gaugeHorizontal k l C w (u+v) = gaugeHorizontal k l C w u + gaugeHorizontal k l C w v := by
  let ρ := footballGaugeRadius k l C w
  let L := footballGaugeLift k l ρ w
  let V := footballVertical k l (footballGauge k l C w)
  have hL : L (u+v) = L u + L v := by
    apply Prod.ext
    · change (↑(-(l : ℝ) * realDot w (u+v) / ((k : ℝ)*ρ)) : ℂ) =
        ↑(-(l : ℝ) * realDot w u / ((k : ℝ)*ρ)) +
        ↑(-(l : ℝ) * realDot w v / ((k : ℝ)*ρ))
      rw [← Complex.ofReal_add]
      congr 1
      simp [realDot,Complex.add_re,Complex.add_im,div_eq_mul_inv]
      ring
    · rfl
  have hd : realDot₂ (L u + L v) V = realDot₂ (L u) V + realDot₂ (L v) V := by
    simp [realDot₂,realDot,Complex.add_re,Complex.add_im]
    ring
  change L (u+v) - (realDot₂ (L (u+v)) V / realDot₂ V V) • V =
    (L u - (realDot₂ (L u) V / realDot₂ V V) • V) +
      (L v - (realDot₂ (L v) V / realDot₂ V V) • V)
  rw [hL,hd,add_div,add_smul]
  abel

def footballGaugeBilinear (k l : ℕ) (C : ℝ) (w u v : ℂ) : ℝ :=
  let ρ := footballGaugeRadius k l C w
  let B := footballB k l ρ w
  B * realDot u v + (l : ℝ)^2 / ((k : ℝ)^2*ρ^2) *
    (1+B) * realDot w u * realDot w v

/-- The evaluated matrix is a real bilinear form on the two-dimensional
Cartesian gauge tangent. -/
def footballGaugeBilinForm (k l : ℕ) (C : ℝ) (w : ℂ) : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (footballGaugeBilinear k l C w) ?_ ?_ ?_ ?_
  · intro u v z
    simp [footballGaugeBilinear,realDot,Complex.add_re,Complex.add_im]
    ring
  · intro c u z
    simp [footballGaugeBilinear,realDot]
    ring
  · intro u v z
    simp [footballGaugeBilinear,realDot,Complex.add_re,Complex.add_im]
    ring
  · intro c u z
    simp [footballGaugeBilinear,realDot]
    ring

theorem footballGaugeBilinForm_apply (k l : ℕ) (C : ℝ) (w u v : ℂ) :
    footballGaugeBilinForm k l C w u v = footballGaugeBilinear k l C w u v := rfl

theorem footballGaugeBilinear_matrix (k l : ℕ) (C : ℝ) (w u v : ℂ) :
    let M := footballGaugeMatrix k l C w
    footballGaugeBilinear k l C w u v =
      M 0 0 * u.re * v.re + M 0 1 * u.re * v.im +
      M 1 0 * u.im * v.re + M 1 1 * u.im * v.im := by
  simp [footballGaugeMatrix,footballCartesianMatrix,footballGaugeBilinear,realDot]
  ring

private theorem footballGaugeBilinear_diag (k l : ℕ) (C : ℝ) (w u : ℂ)
    (hk : 0 < k) (hw : w ∈ footballGaugeDisk l C) :
    footballGaugeBilinear k l C w u u =
      realDot₂ (gaugeHorizontal k l C w u) (gaugeHorizontal k l C w u) := by
  let ρ := footballGaugeRadius k l C w
  have h := footballHorizontal_cartesian k l ρ w u hk (footballGauge_on_level k l C w hk hw).1
  unfold gaugeHorizontal footballGauge
  rw [h]
  simp only [footballGaugeBilinear,realDot,Complex.normSq_apply]
  ring

/-- Equality with the ambient inner product on native horizontal lifts,
obtained by polarization rather than defining a second quotient form. -/
theorem footballGaugeBilinear_horizontal (k l : ℕ) (C : ℝ) (w u v : ℂ)
    (hk : 0 < k) (hw : w ∈ footballGaugeDisk l C) :
    footballGaugeBilinear k l C w u v =
      realDot₂ (gaugeHorizontal k l C w u) (gaugeHorizontal k l C w v) := by
  have hsum := footballGaugeBilinear_diag k l C w (u+v) hk hw
  rw [gaugeHorizontal_add] at hsum
  have hu := footballGaugeBilinear_diag k l C w u hk hw
  have hv := footballGaugeBilinear_diag k l C w v hk hw
  simp only [footballGaugeBilinear,realDot₂,realDot,Prod.fst_add,Prod.snd_add,
    Complex.add_re,Complex.add_im] at hsum hu hv ⊢
  linear_combination (hsum - hu - hv) / 2

theorem footballGaugeBilinear_symm (k l : ℕ) (C : ℝ) (w u v : ℂ) :
    footballGaugeBilinear k l C w u v = footballGaugeBilinear k l C w v u := by
  unfold footballGaugeBilinear realDot
  ring

theorem footballGaugeBilinear_pos (k l : ℕ) (C : ℝ) (w u : ℂ)
    (hk : 0 < k) (hw : w ∈ footballGaugeDisk l C) (hu : u ≠ 0) :
    0 < footballGaugeBilinear k l C w u u := by
  rw [footballGaugeBilinear_diag k l C w u hk hw]
  exact footballHorizontal_cartesian_pos k l (footballGaugeRadius k l C w) w u hk
    (footballGauge_on_level k l C w hk hw).1 hu

theorem footballGaugeMatrix_det (k l : ℕ) (C : ℝ) (w : ℂ) :
    (footballGaugeMatrix k l C w).det = 1 :=
  footballCartesianMatrix_det k l _ w

def footballGaugeRotate (k l : ℕ) (g : circleRoots k) (w : ℂ) : ℂ :=
  ((g.val : ℂ)^l) * w

private theorem footballGaugeRotate_norm (k l : ℕ) (g : circleRoots k) (w : ℂ) :
    Complex.normSq (footballGaugeRotate k l g w) = Complex.normSq w := by
  unfold footballGaugeRotate
  rw [map_mul,map_pow,Circle.normSq_coe,one_pow,one_mul]

theorem footballGaugeRotate_mapsTo (k l : ℕ) (C : ℝ) (g : circleRoots k) :
    Set.MapsTo (footballGaugeRotate k l g) (footballGaugeDisk l C) (footballGaugeDisk l C) := by
  intro w hw
  change (l : ℝ) * Complex.normSq (footballGaugeRotate k l g w) < C
  rw [footballGaugeRotate_norm]
  exact hw

/-- The actual residual root group acts on the positive gauge disk. -/
@[reducible] def footballGaugeResidualAction (k l : ℕ) (C : ℝ) :
    MulAction (circleRoots k) (footballGaugeDisk l C) where
  smul g w := ⟨footballGaugeRotate k l g w.val, footballGaugeRotate_mapsTo k l C g w.property⟩
  one_smul w := by
    apply Subtype.ext
    change (1 : ℂ)^l * w.val = w.val
    rw [one_pow,one_mul]
  mul_smul g h w := by
    apply Subtype.ext
    change (((g.val * h.val : Circle) : ℂ)^l) * w.val =
      (g.val : ℂ)^l * ((h.val : ℂ)^l * w.val)
    rw [Circle.coe_mul,mul_pow,mul_assoc]

/-- This rotation is the restriction of the actual weighted action to the
positive gauge, and not a separately postulated action on the disk. -/
theorem footballGaugeRotate_ambient (k l : ℕ) (C : ℝ) (g : circleRoots k) (w : ℂ) :
    footballGauge k l C (footballGaugeRotate k l g w) =
      (footballAction k l).smul g.val (footballGauge k l C w) := by
  have hg : (g.val : ℂ)^k = 1 := by
    rw [← Circle.coe_pow,g.property,Circle.coe_one]
  have hr : footballGaugeRadius k l C (footballGaugeRotate k l g w) =
      footballGaugeRadius k l C w := by
    unfold footballGaugeRadius
    rw [footballGaugeRotate_norm]
  apply Prod.ext
  · change (footballGaugeRadius k l C (footballGaugeRotate k l g w) : ℂ) =
      (g.val : ℂ)^k * (footballGaugeRadius k l C w : ℂ)
    rw [hr,hg,one_mul]
  · rfl

private theorem footballGaugeRotate_dot (k l : ℕ) (g : circleRoots k) (u v : ℂ) :
    realDot (footballGaugeRotate k l g u) (footballGaugeRotate k l g v) = realDot u v := by
  let b : ℂ := (g.val : ℂ)^l
  have hb : Complex.normSq b = 1 := by
    dsimp only [b]
    rw [map_pow,Circle.normSq_coe,one_pow]
  change realDot (b*u) (b*v) = realDot u v
  simp only [realDot,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] at hb ⊢
  linear_combination (u.re*v.re+u.im*v.im) * hb

theorem footballGaugeBilinear_residual (k l : ℕ) (C : ℝ) (g : circleRoots k) (w u v : ℂ) :
    footballGaugeBilinear k l C (footballGaugeRotate k l g w)
      (footballGaugeRotate k l g u) (footballGaugeRotate k l g v) =
      footballGaugeBilinear k l C w u v := by
  have hr : footballGaugeRadius k l C (footballGaugeRotate k l g w) =
      footballGaugeRadius k l C w := by
    unfold footballGaugeRadius
    rw [footballGaugeRotate_norm]
  unfold footballGaugeBilinear footballB footballA
  simp only [hr,footballGaugeRotate_norm,footballGaugeRotate_dot]

/-- Swap the coordinates of the l-first gauge for the actual k,l action. -/
def footballSouthGauge (k l : ℕ) (C : ℝ) (w : ℂ) : ℂ × ℂ :=
  (footballGauge l k C w).swap

private theorem footballSwap_action (k l : ℕ) (g : Circle) (z : ℂ × ℂ) :
    ((footballAction l k).smul g z).swap = (footballAction k l).smul g z.swap := rfl

theorem footballSouthGauge_on_level (k l : ℕ) (C : ℝ) (w : ℂ)
    (hl : 0 < l) (hw : w ∈ footballGaugeDisk k C) :
    0 < (footballSouthGauge k l C w).2.re ∧
    footballMoment k l (footballSouthGauge k l C w) = -C / 2 := by
  have h := footballGauge_on_level l k C w hl hw
  constructor
  · simpa [footballSouthGauge,footballGauge] using h.1
  · have hs (z : ℂ × ℂ) : footballMoment k l z.swap = footballMoment l k z := by
      unfold footballMoment
      simp only [Prod.fst_swap,Prod.snd_swap,add_comm]
    exact (hs _).trans h.2

theorem footballSouthGaugeRotate_ambient (k l : ℕ) (C : ℝ) (g : circleRoots l) (w : ℂ) :
    footballSouthGauge k l C (footballGaugeRotate l k g w) =
      (footballAction k l).smul g.val (footballSouthGauge k l C w) := by
  unfold footballSouthGauge
  rw [footballGaugeRotate_ambient,footballSwap_action]

private theorem footballSwap_dot (u v : ℂ × ℂ) :
    realDot₂ u.swap v.swap = realDot₂ u v := by
  unfold realDot₂
  simp only [Prod.fst_swap,Prod.snd_swap,add_comm]

private theorem footballSwap_horizontal (k l : ℕ) (z v : ℂ × ℂ) :
    footballHorizontal k l z.swap v.swap =
    (footballHorizontal l k z v).swap := by
  have hv : footballVertical k l z.swap = (footballVertical l k z).swap := rfl
  unfold footballHorizontal
  simp only [hv,footballSwap_dot]
  rfl

/-- The south field is the same construction after the literal isometric
coordinate swap, checked against horizontal lifts of the original action. -/
theorem footballSouthGaugeBilinear_horizontal (k l : ℕ) (C : ℝ) (w u v : ℂ)
    (hl : 0 < l) (hw : w ∈ footballGaugeDisk k C) :
    let z := footballSouthGauge k l C w
    let L := fun a => (footballGaugeLift l k (footballGaugeRadius l k C w) w a).swap
    footballGaugeBilinear l k C w u v =
      realDot₂ (footballHorizontal k l z (L u)) (footballHorizontal k l z (L v)) := by
  simp only [footballSouthGauge,footballSwap_horizontal,footballSwap_dot]
  exact footballGaugeBilinear_horizontal l k C w u v hl hw

#print axioms footballSouthGauge_on_level
#print axioms footballSouthGaugeRotate_ambient
#print axioms footballSouthGaugeBilinear_horizontal
#print axioms footballGaugeBilinForm_apply
#print axioms footballGaugeResidualAction
#print axioms footballGaugeDisk_isOpen
#print axioms footballGaugeRadius_contDiffOn
#print axioms footballGaugeMatrix_contDiffOn
#print axioms footballGaugeBilinear_matrix
#print axioms footballGaugeBilinear_horizontal
#print axioms footballGaugeBilinear_symm
#print axioms footballGaugeBilinear_pos
#print axioms footballGaugeMatrix_det
#print axioms footballGaugeRotate_mapsTo
#print axioms footballGaugeRotate_ambient
#print axioms footballGaugeBilinear_residual
end CannasHarness.Smooth.Ch24Football
