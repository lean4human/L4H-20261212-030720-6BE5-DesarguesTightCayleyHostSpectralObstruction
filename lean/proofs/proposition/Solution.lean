import Target

private def S6_6BE5 : Finset (ZMod 6) := {1, 5}
private def S5_6BE5 : Finset (ZMod 5) := {0, 1, 4}
private def S_6BE5 : Finset (ZMod 6 × ZMod 5) := S6_6BE5 ×ˢ S5_6BE5
private def W_6BE5 : Finset (ZMod 6 × ZMod 5) :=
  ({0, 3} : Finset (ZMod 6)) ×ˢ (Finset.univ : Finset (ZMod 5))

private def A6_6BE5 : Matrix (ZMod 6) (ZMod 6) ℝ :=
  fun x y => if x - y ∈ S6_6BE5 then 1 else 0

private def A5_6BE5 : Matrix (ZMod 5) (ZMod 5) ℝ :=
  fun x y => if x - y ∈ S5_6BE5 then 1 else 0

private def P6_6BE5 : Matrix (ZMod 6) (ZMod 6) ℝ
  | 0, 0 => 1 | 0, 1 => 2  | 0, 2 => 0  | 0, 3 => 2  | 0, 4 => 0  | 0, 5 => 1
  | 1, 0 => 1 | 1, 1 => 1  | 1, 2 => 1  | 1, 3 => -1 | 1, 4 => 1  | 1, 5 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1  | 2, 3 => -1 | 2, 4 => -1 | 2, 5 => 1
  | 3, 0 => 1 | 3, 1 => -2 | 3, 2 => 0  | 3, 3 => 2  | 3, 4 => 0  | 3, 5 => -1
  | 4, 0 => 1 | 4, 1 => -1 | 4, 2 => -1 | 4, 3 => -1 | 4, 4 => 1  | 4, 5 => 1
  | 5, 0 => 1 | 5, 1 => 1  | 5, 2 => -1 | 5, 3 => -1 | 5, 4 => -1 | 5, 5 => -1

private noncomputable def w6_6BE5 : ZMod 6 → ℝ
  | 0 => 1 / 6
  | 1 => 1 / 12
  | 2 => 1 / 4
  | 3 => 1 / 12
  | 4 => 1 / 4
  | 5 => 1 / 6

private noncomputable def Q6_6BE5 : Matrix (ZMod 6) (ZMod 6) ℝ :=
  fun i j => w6_6BE5 i * P6_6BE5 j i

private def d6_6BE5 : ZMod 6 → ℝ
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | 3 => -1
  | 4 => -1
  | 5 => -2

private noncomputable def s5_6BE5 : ℝ := Real.sqrt 5
private noncomputable def c1_6BE5 : ℝ := (s5_6BE5 - 1) / 2
private noncomputable def c2_6BE5 : ℝ := (-s5_6BE5 - 1) / 2

private noncomputable def P5_6BE5 : Matrix (ZMod 5) (ZMod 5) ℝ
  | 0, 0 => 1 | 0, 1 => 2       | 0, 2 => 0        | 0, 3 => 2       | 0, 4 => 0
  | 1, 0 => 1 | 1, 1 => c1_6BE5 | 1, 2 => 1        | 1, 3 => c2_6BE5 | 1, 4 => 1
  | 2, 0 => 1 | 2, 1 => c2_6BE5 | 2, 2 => c1_6BE5  | 2, 3 => c1_6BE5 | 2, 4 => c2_6BE5
  | 3, 0 => 1 | 3, 1 => c2_6BE5 | 3, 2 => -c1_6BE5 | 3, 3 => c1_6BE5 | 3, 4 => -c2_6BE5
  | 4, 0 => 1 | 4, 1 => c1_6BE5 | 4, 2 => -1       | 4, 3 => c2_6BE5 | 4, 4 => -1

private noncomputable def w5_6BE5 : ZMod 5 → ℝ
  | 0 => 1 / 5
  | 1 => 1 / 10
  | 2 => (5 + s5_6BE5) / 20
  | 3 => 1 / 10
  | 4 => (5 - s5_6BE5) / 20

private noncomputable def Q5_6BE5 : Matrix (ZMod 5) (ZMod 5) ℝ :=
  fun i j => w5_6BE5 i * P5_6BE5 j i

private noncomputable def d5_6BE5 : ZMod 5 → ℝ
  | 0 => 3
  | 1 => (1 + s5_6BE5) / 2
  | 2 => (1 + s5_6BE5) / 2
  | 3 => (1 - s5_6BE5) / 2
  | 4 => (1 - s5_6BE5) / 2

private lemma sum_zmod6 (f : ZMod 6 → ℝ) :
    ∑ x : ZMod 6, f x = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 :=
  Fin.sum_univ_six f

private lemma sum_zmod5 (f : ZMod 5 → ℝ) :
    ∑ x : ZMod 5, f x = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

private lemma Q6_mul_P6 : Q6_6BE5 * P6_6BE5 = 1 := by
  ext i j
  rw [Matrix.mul_apply, sum_zmod6, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    (dsimp only; split_ifs with hij
     · cases hij <;> (simp [Q6_6BE5, P6_6BE5, w6_6BE5]; try norm_num)
     · first | exact absurd rfl hij | (simp [Q6_6BE5, P6_6BE5, w6_6BE5]; try norm_num))

private lemma P6_mul_Q6 : P6_6BE5 * Q6_6BE5 = 1 :=
  mul_eq_one_comm.mp Q6_mul_P6

private lemma A6_mul_P6 : A6_6BE5 * P6_6BE5 = P6_6BE5 * Matrix.diagonal d6_6BE5 := by
  ext i j
  rw [Matrix.mul_apply, sum_zmod6, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp +decide [A6_6BE5, P6_6BE5, d6_6BE5] <;>
    norm_num

private lemma Q6_mul_A6_mul_P6 : Q6_6BE5 * A6_6BE5 * P6_6BE5 = Matrix.diagonal d6_6BE5 := by
  rw [Matrix.mul_assoc, A6_mul_P6, ← Matrix.mul_assoc, Q6_mul_P6, one_mul]

private lemma sq_s5_6BE5 : s5_6BE5 ^ 2 = 5 := by
  unfold s5_6BE5
  exact Real.sq_sqrt (by norm_num)

private lemma Q5_mul_P5 : Q5_6BE5 * P5_6BE5 = 1 := by
  have h5 := sq_s5_6BE5
  have h5_3 : s5_6BE5 ^ 3 = 5 * s5_6BE5 := by rw [pow_succ, h5]
  ext i j
  rw [Matrix.mul_apply, sum_zmod5, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    (dsimp only; split_ifs with hij
     · cases hij <;> (simp [Q5_6BE5, P5_6BE5, w5_6BE5, c1_6BE5, c2_6BE5]; try (ring_nf; try simp [h5, h5_3]; try ring))
     · first | exact absurd rfl hij | (simp [Q5_6BE5, P5_6BE5, w5_6BE5, c1_6BE5, c2_6BE5]; try (ring_nf; try simp [h5, h5_3]; try ring)))

private lemma P5_mul_Q5 : P5_6BE5 * Q5_6BE5 = 1 :=
  mul_eq_one_comm.mp Q5_mul_P5

private lemma A5_mul_P5 : A5_6BE5 * P5_6BE5 = P5_6BE5 * Matrix.diagonal d5_6BE5 := by
  have h5 := sq_s5_6BE5
  ext i j
  rw [Matrix.mul_apply, sum_zmod5, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp +decide [A5_6BE5, P5_6BE5, d5_6BE5, c1_6BE5, c2_6BE5] <;>
    nlinarith

private lemma Q5_mul_A5_mul_P5 : Q5_6BE5 * A5_6BE5 * P5_6BE5 = Matrix.diagonal d5_6BE5 := by
  rw [Matrix.mul_assoc, A5_mul_P5, ← Matrix.mul_assoc, Q5_mul_P5, one_mul]

private noncomputable def P_6BE5 : Matrix (ZMod 6 × ZMod 5) (ZMod 6 × ZMod 5) ℝ :=
  fun p q => P6_6BE5 p.1 q.1 * P5_6BE5 p.2 q.2

private noncomputable def Q_6BE5 : Matrix (ZMod 6 × ZMod 5) (ZMod 6 × ZMod 5) ℝ :=
  fun p q => Q6_6BE5 p.1 q.1 * Q5_6BE5 p.2 q.2

private lemma P_mul_Q_6BE5 : P_6BE5 * Q_6BE5 = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, P_6BE5, Q_6BE5, Fintype.sum_prod_type]
  have hfact :
      ∑ x : ZMod 6, ∑ y : ZMod 5, P6_6BE5 a x * P5_6BE5 b y * (Q6_6BE5 x c * Q5_6BE5 y d) =
        (∑ x : ZMod 6, P6_6BE5 a x * Q6_6BE5 x c) * (∑ y : ZMod 5, P5_6BE5 b y * Q5_6BE5 y d) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hfact]
  have h6 : (∑ x : ZMod 6, P6_6BE5 a x * Q6_6BE5 x c) = (1 : Matrix (ZMod 6) (ZMod 6) ℝ) a c := by
    rw [← Matrix.mul_apply, P6_mul_Q6]
  have h5 : (∑ y : ZMod 5, P5_6BE5 b y * Q5_6BE5 y d) = (1 : Matrix (ZMod 5) (ZMod 5) ℝ) b d := by
    rw [← Matrix.mul_apply, P5_mul_Q5]
  rw [h6, h5]
  by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [Matrix.one_apply, hac, hbd]

private lemma adj_eq_kron_6BE5 (p q : ZMod 6 × ZMod 5) :
    tightCayleyAdjacency (ZMod 6 × ZMod 5) S_6BE5 p q = A6_6BE5 p.1 q.1 * A5_6BE5 p.2 q.2 := by
  simp only [tightCayleyAdjacency, A6_6BE5, A5_6BE5, S_6BE5, Finset.mem_product, Prod.fst_sub,
    Prod.snd_sub]
  by_cases h1 : p.1 - q.1 ∈ S6_6BE5 <;> by_cases h2 : p.2 - q.2 ∈ S5_6BE5 <;> simp [h1, h2]

private lemma Q_mul_A_mul_P_6BE5 :
    Q_6BE5 * tightCayleyAdjacency (ZMod 6 × ZMod 5) S_6BE5 * P_6BE5 =
      Matrix.diagonal (fun p : ZMod 6 × ZMod 5 => d6_6BE5 p.1 * d5_6BE5 p.2) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Q_6BE5, P_6BE5, adj_eq_kron_6BE5, Fintype.sum_prod_type]
  have hfact :
      ∑ x : ZMod 6, ∑ y : ZMod 5,
        (∑ u : ZMod 6, ∑ v : ZMod 5,
          Q6_6BE5 a u * Q5_6BE5 b v * (A6_6BE5 u x * A5_6BE5 v y)) *
          (P6_6BE5 x c * P5_6BE5 y d) =
        (∑ x : ZMod 6, (∑ u : ZMod 6, Q6_6BE5 a u * A6_6BE5 u x) * P6_6BE5 x c) *
          (∑ y : ZMod 5, (∑ v : ZMod 5, Q5_6BE5 b v * A5_6BE5 v y) * P5_6BE5 y d) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hinner :
        ∑ u : ZMod 6, ∑ v : ZMod 5, Q6_6BE5 a u * Q5_6BE5 b v * (A6_6BE5 u x * A5_6BE5 v y) =
          (∑ u : ZMod 6, Q6_6BE5 a u * A6_6BE5 u x) * (∑ v : ZMod 5, Q5_6BE5 b v * A5_6BE5 v y) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hinner]
    ring
  rw [hfact]
  have h6 :
      (∑ x : ZMod 6, (∑ u : ZMod 6, Q6_6BE5 a u * A6_6BE5 u x) * P6_6BE5 x c) =
        Matrix.diagonal d6_6BE5 a c := by
    have := congr_fun (congr_fun Q6_mul_A6_mul_P6 a) c
    simpa [Matrix.mul_apply] using this
  have h5 :
      (∑ y : ZMod 5, (∑ v : ZMod 5, Q5_6BE5 b v * A5_6BE5 v y) * P5_6BE5 y d) =
        Matrix.diagonal d5_6BE5 b d := by
    have := congr_fun (congr_fun Q5_mul_A5_mul_P5 b) d
    simpa [Matrix.mul_apply] using this
  rw [h6, h5]
  by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [Matrix.diagonal, hac, hbd]

private def idxToPair_6BE5 : Fin 30 → ZMod 6 × ZMod 5
  | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (0, 2) | ⟨3, _⟩ => (1, 0) | ⟨4, _⟩ => (2, 0)
  | ⟨5, _⟩ => (1, 1) | ⟨6, _⟩ => (1, 2) | ⟨7, _⟩ => (2, 1) | ⟨8, _⟩ => (2, 2) | ⟨9, _⟩ => (5, 3)
  | ⟨10, _⟩ => (5, 4) | ⟨11, _⟩ => (3, 3) | ⟨12, _⟩ => (3, 4) | ⟨13, _⟩ => (4, 3) | ⟨14, _⟩ => (4, 4)
  | ⟨15, _⟩ => (1, 3) | ⟨16, _⟩ => (1, 4) | ⟨17, _⟩ => (2, 3) | ⟨18, _⟩ => (2, 4) | ⟨19, _⟩ => (0, 3)
  | ⟨20, _⟩ => (0, 4) | ⟨21, _⟩ => (3, 1) | ⟨22, _⟩ => (3, 2) | ⟨23, _⟩ => (4, 1) | ⟨24, _⟩ => (4, 2)
  | ⟨25, _⟩ => (3, 0) | ⟨26, _⟩ => (4, 0) | ⟨27, _⟩ => (5, 1) | ⟨28, _⟩ => (5, 2) | ⟨29, _⟩ => (5, 0)
  | ⟨_ + 30, h⟩ => absurd h (by omega)

private def pairToIdx_6BE5 : ZMod 6 × ZMod 5 → Fin 30
  | (0, 0) => ⟨0, by decide⟩  | (0, 1) => ⟨1, by decide⟩  | (0, 2) => ⟨2, by decide⟩
  | (1, 0) => ⟨3, by decide⟩  | (2, 0) => ⟨4, by decide⟩  | (1, 1) => ⟨5, by decide⟩
  | (1, 2) => ⟨6, by decide⟩  | (2, 1) => ⟨7, by decide⟩  | (2, 2) => ⟨8, by decide⟩
  | (5, 3) => ⟨9, by decide⟩  | (5, 4) => ⟨10, by decide⟩ | (3, 3) => ⟨11, by decide⟩
  | (3, 4) => ⟨12, by decide⟩ | (4, 3) => ⟨13, by decide⟩ | (4, 4) => ⟨14, by decide⟩
  | (1, 3) => ⟨15, by decide⟩ | (1, 4) => ⟨16, by decide⟩ | (2, 3) => ⟨17, by decide⟩
  | (2, 4) => ⟨18, by decide⟩ | (0, 3) => ⟨19, by decide⟩ | (0, 4) => ⟨20, by decide⟩
  | (3, 1) => ⟨21, by decide⟩ | (3, 2) => ⟨22, by decide⟩ | (4, 1) => ⟨23, by decide⟩
  | (4, 2) => ⟨24, by decide⟩ | (3, 0) => ⟨25, by decide⟩ | (4, 0) => ⟨26, by decide⟩
  | (5, 1) => ⟨27, by decide⟩ | (5, 2) => ⟨28, by decide⟩ | (5, 0) => ⟨29, by decide⟩

private def equiv30_6BE5 : Fin 30 ≃ ZMod 6 × ZMod 5 where
  toFun := idxToPair_6BE5
  invFun := pairToIdx_6BE5
  left_inv := by decide
  right_inv := by decide

private noncomputable def mu_6BE5 (k : ℕ) : ℝ :=
  if h : k < 30 then
    let p := idxToPair_6BE5 ⟨k, h⟩
    d6_6BE5 p.1 * d5_6BE5 p.2
  else 0

private lemma s5_bounds_6BE5 : (2.23 : ℝ) < s5_6BE5 ∧ s5_6BE5 < (2.24 : ℝ) := by
  have hsq := sq_s5_6BE5
  have hnn : 0 ≤ s5_6BE5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma mu_step_6BE5 (k : ℕ) (hk : k + 1 < 30) : mu_6BE5 (k + 1) ≤ mu_6BE5 k := by
  have hlo := s5_bounds_6BE5.1
  have hhi := s5_bounds_6BE5.2
  have hk' : k < 29 := by omega
  interval_cases k <;>
    simp [mu_6BE5, idxToPair_6BE5, d6_6BE5, d5_6BE5] <;>
    linarith

private lemma mu_antitone_6BE5 (i j : ℕ) (hij : i ≤ j) (hj : j < 30) :
    mu_6BE5 j ≤ mu_6BE5 i := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    by_cases h : i ≤ m
    · exact le_trans (mu_step_6BE5 m hj) (ih h (by omega))
    · have : i = m + 1 := by omega
      subst this; exact le_rfl

private lemma mu_interlace_6BE5 (i : ℕ) (hi : i < 20) :
    mu_6BE5 (i + 10) ≤ desarguesEigenvalue i ∧ desarguesEigenvalue i ≤ mu_6BE5 i := by
  have hlo := s5_bounds_6BE5.1
  have hhi := s5_bounds_6BE5.2
  constructor <;>
    (interval_cases i <;>
      simp [mu_6BE5, idxToPair_6BE5, d6_6BE5, d5_6BE5, desarguesEigenvalue] <;>
      linarith)

private lemma closure_S_6BE5 : AddSubgroup.closure (↑S_6BE5 : Set (ZMod 6 × ZMod 5)) = ⊤ := by
  rw [eq_top_iff]
  intro ⟨a, b⟩ _
  have h10 : ((1 : ZMod 6), (0 : ZMod 5)) ∈ AddSubgroup.closure (↑S_6BE5 : Set (ZMod 6 × ZMod 5)) :=
    AddSubgroup.subset_closure (by decide : ((1 : ZMod 6), (0 : ZMod 5)) ∈ (↑S_6BE5 : Set _))
  have h11 : ((1 : ZMod 6), (1 : ZMod 5)) ∈ AddSubgroup.closure (↑S_6BE5 : Set (ZMod 6 × ZMod 5)) :=
    AddSubgroup.subset_closure (by decide : ((1 : ZMod 6), (1 : ZMod 5)) ∈ (↑S_6BE5 : Set _))
  have h01 : ((0 : ZMod 6), (1 : ZMod 5)) ∈ AddSubgroup.closure (↑S_6BE5 : Set (ZMod 6 × ZMod 5)) := by
    have hsub := AddSubgroup.sub_mem _ h11 h10
    simpa using hsub
  have hab : (a, b) = a.val • ((1 : ZMod 6), (0 : ZMod 5)) + b.val • ((0 : ZMod 6), (1 : ZMod 5)) := by
    ext <;> simp
  rw [hab]
  exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ h10 _) (AddSubgroup.nsmul_mem _ h01 _)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hcard : Fintype.card (ZMod 6 × ZMod 5) = 30 := by decide
  have hScard : S_6BE5.card = 6 := by decide
  have h0 : (0 : ZMod 6 × ZMod 5) ∉ S_6BE5 := by decide
  have hsym : ∀ s : ZMod 6 × ZMod 5, s ∈ S_6BE5 ↔ -s ∈ S_6BE5 := by decide
  have hneg := h (ZMod 6 × ZMod 5) S_6BE5 hcard hScard h0 hsym closure_S_6BE5
  apply hneg
  refine ⟨W_6BE5, mu_6BE5, by decide, by decide, mu_antitone_6BE5, ?_, mu_interlace_6BE5⟩
  have hcp1 :
      (tightCayleyAdjacency (ZMod 6 × ZMod 5) S_6BE5).charpoly =
        (Q_6BE5 * tightCayleyAdjacency (ZMod 6 × ZMod 5) S_6BE5 * P_6BE5).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, P_mul_Q_6BE5, one_mul]
  rw [hcp1, Q_mul_A_mul_P_6BE5, Matrix.charpoly_diagonal]
  symm
  refine Fintype.prod_equiv equiv30_6BE5 _ _ fun j => ?_
  simp [mu_6BE5, equiv30_6BE5, j.isLt]
