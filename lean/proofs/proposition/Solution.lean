import Target

open Matrix
open scoped ComplexOrder

abbrev SqP (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Frame := Matrix (Fin 14) (Fin 3) ℂ

-- The columns of each frame have a common weighted integer representation.
def intSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => intSum f n + f n

lemma intSum_eq (f : ℕ → ℤ) (n : ℕ) : intSum f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [intSum, ih, Fin.sum_univ_castSucc]; rfl

noncomputable def frameOf (n : ℕ) (w : ℕ → ℤ) (v : ℕ → ℕ → ℤ) (d : ℤ) :
    Matrix (Fin n) (Fin 3) ℂ :=
  Matrix.of fun i a => (Real.sqrt ((w i.val : ℝ)/d) : ℂ) * v i.val a.val

lemma frame_dot (n : ℕ) (w : ℕ → ℤ) (v u : ℕ → ℕ → ℤ) (d : ℤ)
    (hw : ∀ i : Fin n, 0 ≤ w i.val) (hd : 0 < d) (a b : Fin 3) :
    ((frameOf n w v d)ᴴ * frameOf n w u d) a b =
    (intSum (fun i => w i * v i a.val * u i b.val) n : ℂ) / d := by
  rw [intSum_eq, Int.cast_sum, Finset.sum_div, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h : ((Real.sqrt ((w i.val : ℝ)/d) : ℂ))^2 = (w i.val : ℂ)/d := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (by exact_mod_cast hw i)
      (by exact_mod_cast hd.le))]
    simp
  simp [frameOf, Matrix.conjTranspose_apply]
  linear_combination (v i.val a.val : ℂ) * (u i.val b.val : ℂ) * h

-- Integer factors of the 15 by 15 block Gram matrix and the chord bound.
def pentD : ℤ := 574307354876912441185893415005083636961675923027644997972313921801158739812186171887996269872618918365288304148473453705971542330000
def pentW : Nat → ℤ
  | 0 => 574307354876912441185893415005083636961675923027644997972313921801158739812186171887996269872618918365288304148473453705971542330
  | 1 => 574307354876912441185893415005083636961675923027644997972313921801158739812186171887996269872618918365288304148473453705971542330
  | 2 => 574307354876912441185893415005083636961675923027644997972313921801158739812186171887996269872618918365288304148473453705971542330
  | 3 => 964446025597732986697924553183376134106619919472634631905262690709762627753768263680157100204405056039404083348822466797270
  | 4 => 440081147594847212989525650526341358894225553172734427878775186054722719266601953048965367956786873666913234154086
  | 5 => 41989858264343550336875953201504598952696301851591564059889283172388658852260478581878231976902406986694
  | 6 => 35277406475395301161365329459369113931219266432117054344685631609798081285982219562059120675630861
  | 7 => 12945305328200855114042070253207365801538702980952169169430770748687667918961467808967163867878262341
  | 8 => 45870996020906800593901599451238185634904828709916455868516481694167008354560528923477159691091758781114165
  | 9 => 13119994133284457782963679141206348720656894214255881569708574006287363446404762123030858542139163743915
  | 10 => 153647911191731797628647440750145550616006279610632384394294737896776229397308123834567580675
  | 11 => 47606767376908161013065258631131105892220455059470467063920385308176842292603104613571199119824215323
  | 12 => 1315311140299719892030282877341322144411506533508421506219124361276283235911182951340229828513143557600000
  | 13 => 76795254949812736009110353799096436852950999730602773340577147887778172605190248904832972988204215545625921318062809362478462234500000
  | _ => 0
def pentV : Nat → Nat → ℤ
  | 0, a => ([1000, 0, 0, 580, 0, -261, 0, 0, 0, 0, 0, 0, 580, 0, 261] : List ℤ).getD a 0
  | 1, a => ([0, 1000, 0, 0, 145, -368, 0, 0, 0, 0, 0, 0, 0, 145, 368] : List ℤ).getD a 0
  | 2, a => ([0, 0, 1000, 261, 368, -500, 0, 0, 0, 0, 0, 0, -261, -368, -500] : List ℤ).getD a 0
  | 3, a => ([0, 0, 0, 595479, -96048, 281880, 580000, 0, -261000, 0, 0, 0, -268279, 96048, -20880] : List ℤ).getD a 0
  | 4, a => ([0, 0, 0, 0, 32872779175, 11227793712, 3713856000, 5756297000, -16280320000, 0, 0, 0, 2095127040, 5156494695, 5052526288] : List ℤ).getD a 0
  | 5, a => ([0, 0, 0, 0, 0, 2080336320251917, -299178304569000, 2093830529632000, -1554100480420000, 0, 0, 0, 853697093709240, -1449496398570880, -526235839831917] : List ℤ).getD a 0
  | 6, a => ([0, 0, 0, 0, 0, 0, 2608512503654030000, 183604487565600000, 1663556367420720000, 3619785197238335580, 0, -1628903338757251011, 1710140791218594580, -873319316161201920, -34653028663468989] : List ℤ).getD a 0
  | 7, a => ([0, 0, 0, 0, 0, 0, 0, 170074482094710000, 75898376810880000, -10649060278804800, 37823431302983435, -91201183009006144, -41532609483898560, 54519235538296885, 15302806198126144] : List ℤ).getD a 0
  | 8, a => ([0, 0, 0, 0, 0, 0, 0, 0, 50794435878000, -22349152458081, 74756731555472, -43756490754628, -24191283118239, -15357266559632, -7037945123372] : List ℤ).getD a 0
  | 9, a => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 2585329195361927, 2413157633182416, 4439178038932272, 2482146659797753, 3045202983941424, -4439178038932272] : List ℤ).getD a 0
  | 10, a => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1204815707754450662959, 292552303815827372544, 133458469612422543360, 69305252904266842721, -292552303815827372544] : List ℤ).getD a 0
  | 11, a => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16844299279372751, 13207653145440, 17744888988894720, -16844299279372751] : List ℤ).getD a 0
  | 12, a => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55990801150603, -254578450060224, 0] : List ℤ).getD a 0
  | 13, a => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] : List ℤ).getD a 0
  | _, _ => 0

def boundD : ℤ := 46557354179857856963355689
def boundW : Nat → ℤ
  | 0 => 1496744648710812345
  | 1 => 25
  | 2 => 35699776604602223504326823835446905
  | _ => 0
def boundV : Nat → Nat → ℤ
  | 0, a => ([466586143, 1649272224, -1147360176] : List ℤ).getD a 0
  | 1, a => ([0, 99782976580720823, -87029333354249568] : List ℤ).getD a 0
  | 2, a => ([0, 0, 1] : List ℤ).getD a 0
  | _, _ => 0


def overlapZ : ℕ → ℕ → ℤ
  | 0,0 => 580
  | 1,1 => 145
  | 2,2 => -500
  | 0,2 => -261
  | 2,0 => 261
  | 1,2 => -368
  | 2,1 => 368
  | _,_ => 0

def blockZ (i j : Fin 5) (a b : Fin 3) : ℤ :=
  if i = j then (if a = b then 1000 else 0)
  else if j = i + 2 then overlapZ a b
  else if j = i + 3 then overlapZ b a else 0

def pentRow (i : Fin 5) (r a : ℕ) := pentV r (3 * ((3*i.val)%5) + a)

lemma gram_check : ∀ i j : Fin 5, ∀ a b : Fin 3,
    intSum (fun r => pentW r * pentRow i r a * pentRow j r b) 14 =
      pentD * blockZ i j a b := by decide +kernel

noncomputable def pentU (i : Fin 5) : Frame := frameOf 14 pentW (pentRow i) (pentD * 1000)
noncomputable def chord : SqP 3 := Matrix.of fun a b => (overlapZ a b : ℂ)/1000

lemma gram_dot (i j : Fin 5) (a b : Fin 3) :
    ((pentU i)ᴴ * pentU j) a b = (blockZ i j a b : ℂ) / 1000 := by
  unfold pentU
  rw [frame_dot _ _ _ _ _ (by decide +kernel) (by decide +kernel), gram_check]
  have h : (pentD : ℂ) ≠ 0 := by norm_num [pentD]
  push_cast
  field_simp

lemma gram_self (i : Fin 5) : (pentU i)ᴴ * pentU i = 1 := by
  ext a b : 1
  rw [gram_dot]
  by_cases h : a = b <;> norm_num [blockZ, Matrix.one_apply, h]

lemma gram_next (i : Fin 5) : (pentU i)ᴴ * pentU (i+1) = 0 := by
  ext a b : 1
  rw [gram_dot]
  have h : i ≠ i+1 ∧ i+1 ≠ i+2 ∧ i+1 ≠ i+3 := by revert i; decide
  simp [blockZ, h.1, h.2.1, h.2.2]

lemma gram_chord (i : Fin 5) : (pentU i)ᴴ * pentU (i+2) = chord := by
  ext a b : 1
  rw [gram_dot]
  have h : i ≠ i+2 := by revert i; decide
  simp [blockZ, h, chord]

noncomputable def capP : ℂ := 399/1000

def ovProd (i j : ℕ) :=
  overlapZ i 0 * overlapZ j 0 + overlapZ i 1 * overlapZ j 1 + overlapZ i 2 * overlapZ j 2

def diffZ (i j : ℕ) :=
  (if i = j then (399:ℤ)^2 * 1000^2 else 0) - 1000^2 * ovProd i j +
  (ovProd i 0 * ovProd 0 j + ovProd i 1 * ovProd 1 j + ovProd i 2 * ovProd 2 j)

lemma diff_check : ∀ a b : Fin 3,
    intSum (fun r => boundW r * boundV r a * boundV r b) 3 =
      boundD * diffZ a b := by decide +kernel

lemma chord_mul (a b : Fin 3) :
    (chord * chordᴴ) a b = (ovProd a b : ℂ) / 1000^2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three, chord, ovProd]
  ring

lemma chord_bound :
    ((capP * capP) • (1 : SqP 3) - chord * chordᴴ +
      (chord * chordᴴ) * (chord * chordᴴ)).PosSemidef := by
  let Y := frameOf 3 boundW boundV (boundD * 1000^4)
  suffices (capP * capP) • (1 : SqP 3) - chord * chordᴴ +
      (chord * chordᴴ) * (chord * chordᴴ) = Yᴴ * Y by
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  ext a b : 1
  unfold Y
  rw [frame_dot _ _ _ _ _ (by decide +kernel) (by decide +kernel), diff_check]
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, chord_mul, Matrix.mul_apply,
    Fin.sum_univ_three]
  simp only [chord_mul, Matrix.one_apply, diffZ, capP, boundD, Fin.val_inj]
  split_ifs <;> push_cast <;> ring!

noncomputable def pentP (i : Fin 5) := pentU i * (pentU i)ᴴ

lemma pent_proj (i : Fin 5) : (pentP i)ᴴ = pentP i ∧ pentP i * pentP i = pentP i := by
  unfold pentP
  constructor
  · simp
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc (pentU i), gram_self, Matrix.mul_one]

lemma pent_orth (i : Fin 5) : pentP i * pentP (i+1) = 0 := by
  unfold pentP
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (pentU i), gram_next, Matrix.mul_zero, Matrix.zero_mul]

lemma range_bound (i : Fin 5) :
    let P := pentP i
    let Q := pentP (i+2)
    let Z := P * Q * P
    ((capP*capP) • P - Z + Z*Z).PosSemidef := by
  let U := pentU i
  let V := pentU (i+2)
  let A := chord * chordᴴ
  have h : pentP i * pentP (i+2) * pentP i = U * A * Uᴴ := by
    have he : A = (Uᴴ * V) * (Uᴴ * V)ᴴ := by unfold A U V; rw [gram_chord]
    rw [he]
    simp only [U, V, pentP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have h₂ : (U * A * Uᴴ) * (U * A * Uᴴ) = U * (A*A) * Uᴴ := by
    have hU : Uᴴ * U = 1 := gram_self i
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (U*A) Uᴴ U,
      hU, Matrix.mul_one, Matrix.mul_assoc U A A]
  change ((capP*capP) • pentP i - pentP i * pentP (i+2) * pentP i +
    (pentP i * pentP (i+2) * pentP i) * (pentP i * pentP (i+2) * pentP i)).PosSemidef
  rw [h, h₂]
  have g := chord_bound.mul_mul_conjTranspose_same U
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one] at g
  exact g

noncomputable def offP (P Q : SqP 14) := Q * P - P * Q * P

lemma cap_pos : 0 < capP := by
  change 0 < (399/1000 : ℂ)
  norm_num

lemma remove_scalar (c : ℂ) (hc : 0 < c) (A : SqP 14) (h : (c • A).PosSemidef) :
    A.PosSemidef := by
  have h' := h.smul (inv_nonneg.mpr hc.le)
  rwa [inv_smul_smul₀ hc.ne'] at h'

lemma lift_bound (P X : SqP 14) (p : ℂ) (hp : 0 < p)
    (hP : Pᴴ = P) (hPP : P*P = P) (hXP : X*P = X) (hPX : P*X = 0)
    (h : (p • P - Xᴴ * X).PosSemidef) :
    (p • (1 : SqP 14) - (Xᴴ * X + X * Xᴴ)).PosSemidef := by
  have hX : Xᴴ * P = 0 := by
    have t := congrArg Matrix.conjTranspose hPX
    simpa [hP] using t
  let Y := p • ((1 : SqP 14) - P) - X * Xᴴ
  have hy : Yᴴ = Y := by
    have hstar := IsSelfAdjoint.of_nonneg hp.le
    simp [Y, hP, hstar.star_eq]
  have g := Matrix.posSemidef_conjTranspose_mul_self Y
  rw [hy] at g
  have hYY := g.add (h.mul_mul_conjTranspose_same X)
  have ident : Y * Y + X * (p • P - Xᴴ * X) * Xᴴ = p • Y := by
    unfold Y
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, hXP,
      smul_sub, Matrix.one_mul, Matrix.mul_one, hPP, hX, Matrix.mul_zero, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P X, hPX, Matrix.zero_mul, smul_zero]
    abel
  rw [ident] at hYY
  have hsum := h.add (remove_scalar p hp Y hYY)
  unfold Y at hsum
  rw [smul_sub] at hsum
  convert hsum using 1
  abel

lemma off_bound (i : Fin 5) :
    let P := pentP i
    let Q := pentP (i+2)
    let X := offP P Q
    ((capP*capP) • (1 : SqP 14) - (Xᴴ * X + X * Xᴴ)).PosSemidef := by
  let P := pentP i
  let Q := pentP (i+2)
  obtain ⟨hP, hPP⟩ := pent_proj i
  obtain ⟨hQ, hQQ⟩ := pent_proj (i+2)
  apply lift_bound P _ _ (mul_pos cap_pos cap_pos) hP hPP
  · unfold offP P
    simp only [Matrix.sub_mul, Matrix.mul_assoc, hPP]
  · unfold offP P
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hPP, sub_self]
  · have idX : (offP P Q)ᴴ * offP P Q = P * Q * P - (P * Q * P) * (P * Q * P) := by
      have redP (M : SqP 14) : M * P * P = M * P := by rw [Matrix.mul_assoc, show P * P = P from hPP]
      have redQ (M : SqP 14) : M * Q * Q = M * Q := by rw [Matrix.mul_assoc, show Q * Q = Q from hQQ]
      have sp : Pᴴ = P := hP
      have sq : Qᴴ = Q := hQ
      simp only [offP, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, sp, sq, Matrix.sub_mul,
        Matrix.mul_sub, ← Matrix.mul_assoc, redP, redQ]
      abel
    change ((capP * capP) • P - (offP P Q)ᴴ * offP P Q).PosSemidef
    rw [idX, sub_sub_eq_add_sub, add_sub_right_comm]
    exact range_bound i

def DensityP (ρ : SqP 14) :=
  ρᴴ = ρ ∧ ρ.trace = 1 ∧ ∀ v : Fin 14 → ℂ, 0 ≤ (star v ⬝ᵥ ρ *ᵥ v).re

noncomputable def evP (ρ A : SqP 14) := (ρ * A).trace.re

lemma density_psd {ρ : SqP 14} (h : DensityP ρ) : ρ.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h.1 ?_
  intro v
  refine Complex.nonneg_iff.mpr ⟨h.2.2 v, ?_⟩
  symm
  apply Complex.conj_eq_iff_im.mp
  change star (star v ⬝ᵥ ρ *ᵥ v) = _
  rw [← Matrix.star_dotProduct, Matrix.star_mulVec, h.1, Matrix.dotProduct_mulVec]

open scoped MatrixOrder in
lemma evP_nonneg {ρ A : SqP 14} (hρ : DensityP ρ) (hA : A.PosSemidef) :
    0 ≤ evP ρ A := by
  let C := CFC.sqrt ρ
  have hC : Cᴴ = C := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hCC : C * C = ρ := CFC.sqrt_mul_sqrt_self ρ (density_psd hρ).nonneg
  have h := (hA.mul_mul_conjTranspose_same C).trace_nonneg
  rw [hC, Matrix.trace_mul_cycle, hCC] at h
  exact (Complex.nonneg_iff.mp h).1

lemma evP_bound {ρ A : SqP 14} (hρ : DensityP ρ) (hA : Aᴴ = A)
    (hs : ((capP*capP) • (1 : SqP 14) - A*A).PosSemidef) :
    |evP ρ A| ≤ 399/1000 := by
  have hc : star capP = capP := (IsSelfAdjoint.of_nonneg cap_pos.le).star_eq
  have plus := (Matrix.posSemidef_conjTranspose_mul_self (capP • (1 : SqP 14) + A)).add hs
  have minus := (Matrix.posSemidef_conjTranspose_mul_self (capP • (1 : SqP 14) - A)).add hs
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hc, hA, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at plus minus
  have hp := evP_nonneg hρ plus
  have hm := evP_nonneg hρ minus
  simp only [evP, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hρ.2.1, smul_eq_mul,
    mul_one, Complex.add_re, Complex.sub_re] at hp hm
  norm_num [capP, Complex.mul_re] at hp hm
  unfold evP
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def dP (P Q : SqP 14) := P*Q*P - Q*P*Q
noncomputable def eP (P Q : SqP 14) := P*Q + Q*P - P*Q*P - Q*P*Q

lemma score_sq (P Q : SqP 14) (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hPP : P*P = P) (hQQ : Q*Q = Q) :
    let X := offP P Q
    let D := dP P Q
    let E := eP P Q
    (D+E)*(D+E) = Xᴴ*X + X*Xᴴ ∧ (D-E)*(D-E) = Xᴴ*X + X*Xᴴ := by
  have redP (M : SqP 14) : M * P * P = M * P := by rw [Matrix.mul_assoc, hPP]
  have redQ (M : SqP 14) : M * Q * Q = M * Q := by rw [Matrix.mul_assoc, hQQ]
  constructor <;>
    simp only [offP, dP, eP, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hP, hQ,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      ← Matrix.mul_assoc, redP, redQ] <;> abel

noncomputable def outP (P : SqP 14) (b : Bool) := if b then P else 1-P
noncomputable def tvP (P Q ρ : SqP 14) :=
  (∑ ab : Bool × Bool,
   let A := outP P ab.1
   let B := outP Q ab.2
   |evP ρ (A*B*A) - evP ρ (B*A*B)|) / 2

lemma tvP_formula (ρ P Q : SqP 14) (hPP : P*P = P) (hQQ : Q*Q = Q) :
    tvP P Q ρ = |evP ρ (dP P Q)| + |evP ρ (eP P Q)| := by
  have sub (A B : SqP 14) : evP ρ A - evP ρ B = evP ρ (A-B) := by
    simp [evP, Matrix.mul_sub]
  have neg (A : SqP 14) : evP ρ (-A) = -evP ρ A := by simp [evP]
  have h₁ : P * (1-Q) * P - (1-Q)*P*(1-Q) = eP P Q := by
    simp only [eP, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  have h₂ : (1-P)*Q*(1-P) - Q*(1-P)*Q = -eP P Q := by
    simp only [eP, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hQQ]
    abel
  have h₃ : (1-P)*(1-Q)*(1-P) - (1-Q)*(1-P)*(1-Q) = -dP P Q := by
    simp only [dP, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hPP, hQQ]
    abel
  simp only [tvP, Fintype.sum_prod_type, Fintype.sum_bool, outP, Bool.false_eq_true, ↓reduceIte,
    sub, h₁, h₂, h₃, neg, abs_neg]
  unfold dP
  ring

lemma tvP_bound (i : Fin 5) (ρ : SqP 14) (hρ : DensityP ρ) :
    tvP (pentP i) (pentP (i+2)) ρ ≤ 399/1000 := by
  let P := pentP i
  let Q := pentP (i+2)
  have hp : Pᴴ = P := (pent_proj i).1
  have hq : Qᴴ = Q := (pent_proj (i+2)).1
  have hpp : P*P = P := (pent_proj i).2
  have hqq : Q*Q = Q := (pent_proj (i+2)).2
  have d : (dP P Q)ᴴ = dP P Q := by
    simp only [dP, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hp, hq, Matrix.mul_assoc]
  have e : (eP P Q)ᴴ = eP P Q := by
    simp only [eP, Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hp, hq, Matrix.mul_assoc]
    abel
  obtain ⟨h₁,h₂⟩ := score_sq P Q hp hq hpp hqq
  have plus := evP_bound (A := dP P Q + eP P Q) hρ (by rw [Matrix.conjTranspose_add, d, e])
    (by rw [h₁]; exact off_bound i)
  have minus := evP_bound (A := dP P Q - eP P Q) hρ (by rw [Matrix.conjTranspose_sub, d, e])
    (by rw [h₂]; exact off_bound i)
  change tvP P Q ρ ≤ _
  rw [tvP_formula _ _ _ hpp hqq]
  simp only [evP, Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re, abs_le] at plus minus
  unfold evP
  rw [abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

-- A state obtained by adding the first column from each frame.
noncomputable def sumU : Frame := ∑ i, pentU i
noncomputable def pentDiag : SqP 3 :=
  diagonal ![(54/25 : ℂ), 129/100, 0]

lemma sumU_dot (i : Fin 5) : (pentU i)ᴴ * sumU = pentDiag := by
  have h₃ : (pentU i)ᴴ * pentU (i+3) = chordᴴ := by
    have a := congrArg Matrix.conjTranspose (gram_chord (i+3))
    have h : i+3+2 = i := by exact (show ∀ j : Fin 5, j+3+2 = j by decide) i
    simpa only [h, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using a
  have h₄ : (pentU i)ᴴ * pentU (i+4) = 0 := by
    have a := congrArg Matrix.conjTranspose (gram_next (i+4))
    have h : i+4+1 = i := by exact (show ∀ j : Fin 5, j+4+1 = j by decide) i
    simpa only [h, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using a
  have e : sumU = pentU i + pentU (i+1) + pentU (i+2) + pentU (i+3) + pentU (i+4) := by
    unfold sumU
    rw [← Equiv.sum_comp (Equiv.addLeft i) pentU]
    simp [Fin.sum_univ_succ, ← add_assoc]
  rw [e, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
    gram_self, gram_next, gram_chord, h₃, h₄, add_zero, add_zero]
  ext a b : 1
  fin_cases a <;> fin_cases b <;>
    norm_num [chord, pentDiag, overlapZ, Matrix.one_apply, Matrix.diagonal_apply]

noncomputable def seedP : SqP 3 := diagonal ![(5/54 : ℂ), 0, 0]
noncomputable def rhoP : SqP 14 := sumU * seedP * sumUᴴ

lemma rhoP_state : DensityP rhoP := by
  have hZ : seedP.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num
    positivity
  have hρ : rhoP.PosSemidef := hZ.mul_mul_conjTranspose_same _
  refine ⟨hρ.isHermitian, ?_, fun v => (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg v)).1⟩
  have hs : sumUᴴ * sumU = ∑ _i : Fin 5, pentDiag := by
    conv => lhs; arg 1; unfold sumU
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    simp only [sumU_dot]
  rw [rhoP, Matrix.trace_mul_cycle, hs, Matrix.sum_mul, Matrix.trace_sum]
  norm_num [pentDiag, seedP, Matrix.trace, Matrix.mul_diagonal, Fin.sum_univ_three]

lemma rhoP_each (i : Fin 5) : (rhoP * pentP i).trace = 54/125 := by
  have hu : sumUᴴ * pentU i = pentDiagᴴ := by
    simpa using congrArg Matrix.conjTranspose (sumU_dot i)
  rw [pentP, ← Matrix.mul_assoc, Matrix.trace_mul_comm, rhoP]
  rw [Matrix.mul_assoc (sumU * seedP), hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sumU_dot]
  norm_num [pentDiag, seedP, Matrix.trace, Matrix.mul_diagonal, Fin.sum_univ_three]
  rw [map_ofNat, map_ofNat]
  norm_num

lemma rhoP_total : evP rhoP (∑ i, pentP i) = 54/25 := by
  rw [evP, Matrix.mul_sum, Matrix.trace_sum]
  simp only [rhoP_each]
  norm_num

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  obtain ⟨L, t, m, hL, ht, ⟨i,hi⟩, _, hm⟩ := h 14 (by decide) pentP pent_proj pent_orth
  have lo : evP rhoP (∑ j, pentP j) ≤ L := hL.2 rhoP rhoP_state
  rw [rhoP_total] at lo
  have bounds (j : Fin 5) : 0 ≤ t j ∧ t j ≤ 399/1000 := by
    obtain ⟨ρ, hρ, he⟩ := (ht j).1
    change tvP (pentP j) (pentP (j+2)) ρ = t j at he
    rw [← he]
    constructor
    · rw [tvP_formula _ _ _ (pent_proj j).2 (pent_proj (j+2)).2]
      positivity
    · exact tvP_bound j ρ hρ
  have hu := mul_le_mul (bounds i).2 (bounds (i+1)).2 (bounds (i+1)).1 (by norm_num)
  rw [hi] at hu
  linarith
