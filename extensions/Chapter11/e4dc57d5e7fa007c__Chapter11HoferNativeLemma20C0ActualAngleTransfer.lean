import CannasHarness.Chapter11HoferNativeBishopS3AffineActualCharacteristicLeaves

/-! A genuine continuous angular increment is carried from one
nowhere-zero loop to a uniformly close one. Only their real ratio
uses a principal argument, on the actual open right half-plane. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

local notation "J" => (Icc (0:ℝ) 1)
local notation "k" => (2*Real.pi)

def nativeHoferBoundaryHasActualAngleIncrement (q : ℝ→ℂ) (m : ℝ) : Prop :=
  ∃ θ : ℝ→ℝ, ContinuousOn θ J ∧
    (∀ t∈J,q t=(‖q t‖ : ℂ)*Complex.exp ((θ t:ℂ)*Complex.I)) ∧
    θ 1-θ 0=k*m

theorem native_hofer_boundary_ratio_right_half_plane_of_uniform_close {z w : ℂ}
    (h : ‖w-z‖<‖z‖) : 0<(w/z).re := by
  have hz : z≠0 := norm_pos_iff.mp ((norm_nonneg (w-z)).trans_lt h)
  let d := (w-z)/z
  have hd : ‖d‖<1 := by
    change ‖(w-z)/z‖<1
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hz)).mpr h
  have hr := Complex.abs_re_le_norm d
  have he : w/z=1+d := by
    change w/z=1+(w-z)/z
    field_simp [hz]
    ring
  rw [he,Complex.add_re,Complex.one_re]
  linarith only [hd,hr,neg_abs_le d.re]

theorem native_hofer_boundary_transfer_actual_angle_increment_of_close
    {p q : ℝ→ℂ} (hp : ContinuousOn p J) (hq : ContinuousOn q J)
    (hP : p 1=p 0) (hQ : q 1=q 0) (hClose : ∀ t∈J,‖q t-p t‖<‖p t‖)
    {m : ℝ} (hAngle : nativeHoferBoundaryHasActualAngleIncrement p m) :
    nativeHoferBoundaryHasActualAngleIncrement q m := by
  obtain ⟨θ,hθ,hPhase,hEnd⟩ := hAngle
  let R := fun t=>q t/p t
  let δ := fun t=>Complex.arg (R t)
  have hPN (t : ℝ) (ht : t∈J) : p t≠0 :=
    norm_pos_iff.mp ((norm_nonneg (q t-p t)).trans_lt (hClose t ht))
  have hR : ContinuousOn R J := hq.div hp hPN
  have hSlit : MapsTo R J Complex.slitPlane := by
    intro t ht
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (native_hofer_boundary_ratio_right_half_plane_of_uniform_close (hClose t ht)))
  have hδ : ContinuousOn δ J := Complex.continuousOn_arg.comp hR hSlit
  have hδ01 : δ 1=δ 0 := by
    change Complex.arg (q 1/p 1)=Complex.arg (q 0/p 0)
    rw [hP,hQ]
  refine ⟨fun t=>θ t+δ t,hθ.add hδ,?_,?_⟩
  · intro t ht
    have hMul : q t=p t*R t := by
      change q t=p t*(q t/p t)
      rw [←mul_div_assoc,mul_comm (p t) (q t),mul_div_cancel_right₀ _ (hPN t ht)]
    have hNorm : ‖q t‖=‖p t‖*‖R t‖ := (congrArg norm hMul).trans (norm_mul _ _)
    have hArg : R t=(‖R t‖:ℂ)*Complex.exp ((δ t:ℂ)*Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (R t)).symm
    have hAdd : ((θ t+δ t : ℝ):ℂ)*Complex.I=(θ t:ℂ)*Complex.I+(δ t:ℂ)*Complex.I := by
      push_cast
      ring
    calc
      q t=p t*R t := hMul
      _=((‖p t‖:ℂ)*Complex.exp ((θ t:ℂ)*Complex.I))*
          ((‖R t‖:ℂ)*Complex.exp ((δ t:ℂ)*Complex.I)) :=
        congrArg₂ (·*·) (hPhase t ht) hArg
      _=_ := by rw [hAdd,Complex.exp_add,hNorm,Complex.ofReal_mul]; ring
  · change θ 1+δ 1-(θ 0+δ 0)=k*m
    rw [hδ01]
    linarith only [hEnd]

theorem native_hofer_metric_relatively_local_constant_preconnected
    {X Y : Type*} [MetricSpace X] {T : Set X} (hT : IsPreconnected T) (f : X→Y)
    (hLoc : ∀ x∈T,∃ δ>0,∀ y∈T,dist y x<δ→f y=f x)
    {x y : X} (hx : x∈T) (hy : y∈T) : f x=f y := by
  let C : Set T := {z | f z.val=f x}
  have hC : IsOpen C := by
    refine Metric.isOpen_iff.mpr ?_
    intro a ha
    obtain ⟨δ,hδ,h⟩ := hLoc a.val a.property
    refine ⟨δ,hδ,?_⟩
    intro b hb
    exact (h b.val b.property (show dist b.val a.val<δ from hb)).trans ha
  have hC' : IsOpen Cᶜ := by
    refine Metric.isOpen_iff.mpr ?_
    intro a ha
    obtain ⟨δ,hδ,h⟩ := hLoc a.val a.property
    refine ⟨δ,hδ,?_⟩
    intro b hb hcb
    exact ha ((h b.val b.property (show dist b.val a.val<δ from hb)).symm.trans hcb)
  by_contra h
  letI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hT
  have hBad := (isPreconnected_univ : IsPreconnected (univ : Set T)) C Cᶜ hC hC'
    (by simp) ⟨⟨x,hx⟩,mem_univ _,rfl⟩ ⟨⟨y,hy⟩,mem_univ _,fun he=>h he.symm⟩
  simp [inter_compl_self] at hBad

theorem native_hofer_boundary_actual_angle_increment_unique
    {q : ℝ→ℂ} (hN : ∀ t∈J,q t≠0)
    {m n : ℝ} (hm : nativeHoferBoundaryHasActualAngleIncrement q m)
    (hn : nativeHoferBoundaryHasActualAngleIncrement q n) : m=n := by
  obtain ⟨θ,hθ,hq,hθ01⟩ := hm
  obtain ⟨φ,hφ,hq',hφ01⟩ := hn
  let F := fun t=>(θ t-φ t)/k
  have hK : k≠0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hF : ContinuousOn F J := (hθ.sub hφ).div_const k
  let A : Set ℝ := range ((↑) : ℤ→ℝ)
  have hMap : MapsTo F J A := by
    intro t ht
    have hN' : (‖q t‖:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hN t ht))
    have hE : Complex.exp ((θ t:ℂ)*Complex.I)=Complex.exp ((φ t:ℂ)*Complex.I) :=
      mul_left_cancel₀ hN' ((hq t ht).symm.trans (hq' t ht))
    obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE
    have hJ : θ t=φ t+(j:ℝ)*k := by
      simpa [Complex.mul_im] using congrArg Complex.im hj
    refine ⟨j,?_⟩
    change (j:ℝ)=(θ t-φ t)/k
    exact ((div_eq_iff hK).mpr (by linarith only [hJ])).symm
  have hLocal (x : ℝ) (hx : x∈J) : ∃ δ>0,∀ y∈J,dist y x<δ→F y=F x := by
    obtain ⟨δ,hδ,hNear⟩ := Metric.continuousWithinAt_iff.mp (hF x hx) 1 zero_lt_one
    refine ⟨δ,hδ,?_⟩
    intro y hy hyv
    obtain ⟨i,hi⟩ := hMap hx
    obtain ⟨j,hj⟩ := hMap hy
    have hDist := hNear hy hyv
    have hDiff : |(j:ℝ)-(i:ℝ)|<1 := by
      rw [←hj,←hi,Real.dist_eq] at hDist
      exact hDist
    have hji : j=i := by
      by_contra hz
      have hi1 : (1:ℤ)≤|j-i| := (Int.add_one_le_iff).mpr (abs_pos.mpr (sub_ne_zero.mpr hz))
      have hiR : (1:ℝ)≤|(↑(j-i):ℝ)| := by exact_mod_cast hi1
      rw [Int.cast_sub] at hiR
      exact (not_lt_of_ge hiR) hDiff
    exact hj.symm.trans ((congrArg ((↑) : ℤ→ℝ) hji).trans hi)
  have hEq : F 1=F 0 := native_hofer_metric_relatively_local_constant_preconnected isPreconnected_Icc
    F hLocal (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one)
  have he := congrArg (fun x : ℝ=>x*k) hEq
  change (θ 1-φ 1)/k*k=(θ 0-φ 0)/k*k at he
  rw [div_mul_cancel₀ _ hK,div_mul_cancel₀ _ hK] at he
  apply mul_left_cancel₀ hK
  linarith only [he,hθ01,hφ01]

#print axioms native_hofer_boundary_ratio_right_half_plane_of_uniform_close
#print axioms native_hofer_boundary_transfer_actual_angle_increment_of_close
#print axioms native_hofer_metric_relatively_local_constant_preconnected
#print axioms native_hofer_boundary_actual_angle_increment_unique
end CannasHarness.Smooth.Ch11HoferNativeBubble
