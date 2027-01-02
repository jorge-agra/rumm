$( What solver3.rmm needs of set.mm (metamath/set.mm, as in GinoGiotto/mm-tactics, sha256
   099864b6785c45be...): the theorems it proves or cites, without their proofs, and their syntax.
   Made by tests/tools/cut_setmm.py: set.mm cut after re2luk3, then `--for solver3.rmm`. $)

$c ( $.
$c ) $.
$c -> $.
$c -. $.
$c wff $.
$c |- $.
$( $j syntax 'wff'; syntax '|-' as 'wff'; unambiguous 'klr 5'; $)
$v ph $.
$v ps $.
$v ch $.
$v th $.
$v ta $.
$v et $.
$v ze $.
$v si $.
$v rh $.
$v mu $.
$v la $.
$v ka $.
wph $f wff ph $.
wps $f wff ps $.
wch $f wff ch $.
wth $f wff th $.
wta $f wff ta $.
wet $f wff et $.
wze $f wff ze $.
wsi $f wff si $.
wrh $f wff rh $.
wmu $f wff mu $.
wla $f wff la $.
wka $f wff ka $.
wn $a wff -. ph $.
wi $a wff ( ph -> ps ) $.
${
min $e |- ph $.
maj $e |- ( ph -> ps ) $.
ax-mp $a |- ps $.
$}
${
a1i.1 $e |- ph $.
a1i $p |- ( ps -> ph ) $= ? $.
$}
${
syl.1 $e |- ( ph -> ps ) $.
syl.2 $e |- ( ps -> ch ) $.
syl $p |- ( ph -> ch ) $= ? $.
$}
id $p |- ( ph -> ph ) $= ? $.
idd $p |- ( ph -> ( ps -> ps ) ) $= ? $.
${
a1d.1 $e |- ( ph -> ps ) $.
a1d $p |- ( ph -> ( ch -> ps ) ) $= ? $.
$}
2a1 $p |- ( ph -> ( ps -> ( ch -> ph ) ) ) $= ? $.
${
syl5.1 $e |- ( ph -> ps ) $.
syl5.2 $e |- ( ch -> ( ps -> th ) ) $.
syl5 $p |- ( ch -> ( ph -> th ) ) $= ? $.
$}
pm2.27 $p |- ( ph -> ( ( ph -> ps ) -> ps ) ) $= ? $.
pm2.43 $p |- ( ( ph -> ( ph -> ps ) ) -> ( ph -> ps ) ) $= ? $.
imim2 $p |- ( ( ph -> ps ) -> ( ( ch -> ph ) -> ( ch -> ps ) ) ) $= ? $.
imim1 $p |- ( ( ph -> ps ) -> ( ( ps -> ch ) -> ( ph -> ch ) ) ) $= ? $.
pm2.83 $p |- ( ( ph -> ( ps -> ch ) ) -> ( ( ph -> ( ch -> th ) ) -> ( ph -> ( ps -> th ) ) ) ) $= ? $.
peirceroll $p |- ( ( ( ( ph -> ps ) -> ph ) -> ph ) -> ( ( ( ph -> ps ) -> ch ) -> ( ( ch -> ph ) -> ph ) ) ) $= ? $.
pm2.04 $p |- ( ( ph -> ( ps -> ch ) ) -> ( ps -> ( ph -> ch ) ) ) $= ? $.
imim12 $p |- ( ( ph -> ps ) -> ( ( ch -> th ) -> ( ( ps -> ch ) -> ( ph -> th ) ) ) ) $= ? $.
jarr $p |- ( ( ( ph -> ps ) -> ch ) -> ( ps -> ch ) ) $= ? $.
pm2.86 $p |- ( ( ( ph -> ps ) -> ( ph -> ch ) ) -> ( ph -> ( ps -> ch ) ) ) $= ? $.
loolin $p |- ( ( ( ph -> ps ) -> ( ps -> ph ) ) -> ( ps -> ph ) ) $= ? $.
loowoz $p |- ( ( ( ph -> ps ) -> ( ph -> ch ) ) -> ( ( ps -> ph ) -> ( ps -> ch ) ) ) $= ? $.
con4 $p |- ( ( -. ph -> -. ps ) -> ( ps -> ph ) ) $= ? $.
${
pm2.21d.1 $e |- ( ph -> -. ps ) $.
pm2.21d $p |- ( ph -> ( ps -> ch ) ) $= ? $.
$}
pm2.21 $p |- ( -. ph -> ( ph -> ps ) ) $= ? $.
pm2.24 $p |- ( ph -> ( -. ph -> ps ) ) $= ? $.
jarl $p |- ( ( ( ph -> ps ) -> ch ) -> ( -. ph -> ch ) ) $= ? $.
pm2.18 $p |- ( ( -. ph -> ph ) -> ph ) $= ? $.
${
pm2.18i.1 $e |- ( -. ph -> ph ) $.
pm2.18i $p |- ph $= ? $.
$}
notnotr $p |- ( -. -. ph -> ph ) $= ? $.
con2 $p |- ( ( ph -> -. ps ) -> ( ps -> -. ph ) ) $= ? $.
notnot $p |- ( ph -> -. -. ph ) $= ? $.
con1 $p |- ( ( -. ph -> ps ) -> ( -. ps -> ph ) ) $= ? $.
${
pm2.24i.1 $e |- ph $.
pm2.24i $p |- ( -. ph -> ps ) $= ? $.
$}
${
pm2.24d.1 $e |- ( ph -> ps ) $.
pm2.24d $p |- ( ph -> ( -. ps -> ch ) ) $= ? $.
$}
con3 $p |- ( ( ph -> ps ) -> ( -. ps -> -. ph ) ) $= ? $.
pm3.2im $p |- ( ph -> ( ps -> -. ( ph -> -. ps ) ) ) $= ? $.
jcn $p |- ( ph -> ( -. ps -> -. ( ph -> ps ) ) ) $= ? $.
simprim $p |- ( -. ( ph -> -. ps ) -> ps ) $= ? $.
simplim $p |- ( -. ( ph -> ps ) -> ph ) $= ? $.
pm2.5g $p |- ( -. ( ph -> ps ) -> ( -. ph -> ch ) ) $= ? $.
pm2.5 $p |- ( -. ( ph -> ps ) -> ( -. ph -> ps ) ) $= ? $.
conax1 $p |- ( -. ( ph -> ps ) -> -. ps ) $= ? $.
conax1k $p |- ( -. ( ph -> ps ) -> ( ch -> -. ps ) ) $= ? $.
pm2.51 $p |- ( -. ( ph -> ps ) -> ( ph -> -. ps ) ) $= ? $.
pm2.52 $p |- ( -. ( ph -> ps ) -> ( -. ph -> -. ps ) ) $= ? $.
pm2.521g $p |- ( -. ( ph -> ps ) -> ( ps -> ch ) ) $= ? $.
pm2.521g2 $p |- ( -. ( ph -> ps ) -> ( ch -> ph ) ) $= ? $.
pm2.521 $p |- ( -. ( ph -> ps ) -> ( ps -> ph ) ) $= ? $.
expt $p |- ( ( -. ( ph -> -. ps ) -> ch ) -> ( ph -> ( ps -> ch ) ) ) $= ? $.
impt $p |- ( ( ph -> ( ps -> ch ) ) -> ( -. ( ph -> -. ps ) -> ch ) ) $= ? $.
${
jad.1 $e |- ( ph -> ( -. ps -> th ) ) $.
jad.2 $e |- ( ph -> ( ch -> th ) ) $.
jad $p |- ( ph -> ( ( ps -> ch ) -> th ) ) $= ? $.
$}
pm2.01 $p |- ( ( ph -> -. ph ) -> -. ph ) $= ? $.
pm2.6 $p |- ( ( -. ph -> ps ) -> ( ( ph -> ps ) -> ps ) ) $= ? $.
pm2.61 $p |- ( ( ph -> ps ) -> ( ( -. ph -> ps ) -> ps ) ) $= ? $.
pm2.65 $p |- ( ( ph -> ps ) -> ( ( ph -> -. ps ) -> -. ph ) ) $= ? $.
peirce $p |- ( ( ( ph -> ps ) -> ph ) -> ph ) $= ? $.
looinv $p |- ( ( ( ph -> ps ) -> ps ) -> ( ( ps -> ph ) -> ph ) ) $= ? $.
bijust0 $p |- -. ( ( ph -> ph ) -> -. ( ph -> ph ) ) $= ? $.
bijust $p |- -. ( ( -. ( ( ph -> ps ) -> -. ( ps -> ph ) ) -> -. ( ( ph -> ps ) -> -. ( ps -> ph ) ) ) -> -. ( -. ( ( ph -> ps ) -> -. ( ps -> ph ) ) -> -. ( ( ph -> ps ) -> -. ( ps -> ph ) ) ) ) $= ? $.
$c <-> $.
wb $a wff ( ph <-> ps ) $.
df-bi $a |- -. ( ( ( ph <-> ps ) -> -. ( ( ph -> ps ) -> -. ( ps -> ph ) ) ) -> -. ( -. ( ( ph -> ps ) -> -. ( ps -> ph ) ) -> ( ph <-> ps ) ) ) $.
impbi $p |- ( ( ph -> ps ) -> ( ( ps -> ph ) -> ( ph <-> ps ) ) ) $= ? $.
dfbi1 $p |- ( ( ph <-> ps ) <-> -. ( ( ph -> ps ) -> -. ( ps -> ph ) ) ) $= ? $.
biimp $p |- ( ( ph <-> ps ) -> ( ph -> ps ) ) $= ? $.
${
biimpi.1 $e |- ( ph <-> ps ) $.
biimpi $p |- ( ph -> ps ) $= ? $.
$}
biimpr $p |- ( ( ph <-> ps ) -> ( ps -> ph ) ) $= ? $.
bicom1 $p |- ( ( ph <-> ps ) -> ( ps <-> ph ) ) $= ? $.
bicom $p |- ( ( ph <-> ps ) <-> ( ps <-> ph ) ) $= ? $.
${
biimpri.1 $e |- ( ph <-> ps ) $.
biimpri $p |- ( ps -> ph ) $= ? $.
$}
biid $p |- ( ph <-> ph ) $= ? $.
biidd $p |- ( ph -> ( ps <-> ps ) ) $= ? $.
pm5.1im $p |- ( ph -> ( ps -> ( ph <-> ps ) ) ) $= ? $.
monothetic $p |- ( ( ph -> ph ) <-> ( ps -> ps ) ) $= ? $.
pm5.74 $p |- ( ( ph -> ( ps <-> ch ) ) <-> ( ( ph -> ps ) <-> ( ph -> ch ) ) ) $= ? $.
notnotb $p |- ( ph <-> -. -. ph ) $= ? $.
con34b $p |- ( ( ph -> ps ) <-> ( -. ps -> -. ph ) ) $= ? $.
notbi $p |- ( ( ph <-> ps ) <-> ( -. ph <-> -. ps ) ) $= ? $.
${
notbii.1 $e |- ( ph <-> ps ) $.
notbii $p |- ( -. ph <-> -. ps ) $= ? $.
$}
imbi12 $p |- ( ( ph <-> ps ) -> ( ( ch <-> th ) -> ( ( ph -> ch ) <-> ( ps -> th ) ) ) ) $= ? $.
imbi1 $p |- ( ( ph <-> ps ) -> ( ( ph -> ch ) <-> ( ps -> ch ) ) ) $= ? $.
imbi2 $p |- ( ( ph <-> ps ) -> ( ( ch -> ph ) <-> ( ch -> ps ) ) ) $= ? $.
bibi1 $p |- ( ( ph <-> ps ) -> ( ( ph <-> ch ) <-> ( ps <-> ch ) ) ) $= ? $.
bitr3 $p |- ( ( ph <-> ps ) -> ( ( ph <-> ch ) -> ( ps <-> ch ) ) ) $= ? $.
con2bi $p |- ( ( ph <-> -. ps ) <-> ( ps <-> -. ph ) ) $= ? $.
con1b $p |- ( ( -. ph -> ps ) <-> ( -. ps -> ph ) ) $= ? $.
con2b $p |- ( ( ph -> -. ps ) <-> ( ps -> -. ph ) ) $= ? $.
biimt $p |- ( ph -> ( ps <-> ( ph -> ps ) ) ) $= ? $.
pm5.5 $p |- ( ph -> ( ( ph -> ps ) <-> ps ) ) $= ? $.
mtt $p |- ( -. ph -> ( -. ps <-> ( ps -> ph ) ) ) $= ? $.
imnot $p |- ( -. ps -> ( ( ph -> ps ) <-> -. ph ) ) $= ? $.
pm5.501 $p |- ( ph -> ( ps <-> ( ph <-> ps ) ) ) $= ? $.
ibib $p |- ( ( ph -> ps ) <-> ( ph -> ( ph <-> ps ) ) ) $= ? $.
ibibr $p |- ( ( ph -> ps ) <-> ( ph -> ( ps <-> ph ) ) ) $= ? $.
nbn2 $p |- ( -. ph -> ( -. ps <-> ( ph <-> ps ) ) ) $= ? $.
bibif $p |- ( -. ps -> ( ( ph <-> ps ) <-> -. ph ) ) $= ? $.
pm5.21im $p |- ( -. ph -> ( -. ps -> ( ph <-> ps ) ) ) $= ? $.
pm5.18 $p |- ( ( ph <-> ps ) <-> -. ( ph <-> -. ps ) ) $= ? $.
xor3 $p |- ( -. ( ph <-> ps ) <-> ( ph <-> -. ps ) ) $= ? $.
nbbn $p |- ( ( -. ph <-> ps ) <-> -. ( ph <-> ps ) ) $= ? $.
biass $p |- ( ( ( ph <-> ps ) <-> ch ) <-> ( ph <-> ( ps <-> ch ) ) ) $= ? $.
biluk $p |- ( ( ph <-> ps ) <-> ( ( ch <-> ps ) <-> ( ph <-> ch ) ) ) $= ? $.
pm5.19 $p |- -. ( ph <-> -. ph ) $= ? $.
bi2.04 $p |- ( ( ph -> ( ps -> ch ) ) <-> ( ps -> ( ph -> ch ) ) ) $= ? $.
pm5.4 $p |- ( ( ph -> ( ph -> ps ) ) <-> ( ph -> ps ) ) $= ? $.
imdi $p |- ( ( ph -> ( ps -> ch ) ) <-> ( ( ph -> ps ) -> ( ph -> ch ) ) ) $= ? $.
pm5.41 $p |- ( ( ( ph -> ps ) -> ( ph -> ch ) ) <-> ( ph -> ( ps -> ch ) ) ) $= ? $.
imbibi $p |- ( ( ( ph -> ps ) <-> ch ) -> ( ph -> ( ps <-> ch ) ) ) $= ? $.
pm4.8 $p |- ( ( ph -> -. ph ) <-> -. ph ) $= ? $.
pm4.81 $p |- ( ( -. ph -> ph ) <-> ph ) $= ? $.
imim21b $p |- ( ( ps -> ph ) -> ( ( ( ph -> ch ) -> ( ps -> th ) ) <-> ( ps -> ( ch -> th ) ) ) ) $= ? $.
$c /\ $.
wa $a wff ( ph /\ ps ) $.
df-an $a |- ( ( ph /\ ps ) <-> -. ( ph -> -. ps ) ) $.
pm4.63 $p |- ( -. ( ph -> -. ps ) <-> ( ph /\ ps ) ) $= ? $.
pm4.67 $p |- ( -. ( -. ph -> -. ps ) <-> ( -. ph /\ ps ) ) $= ? $.
imnan $p |- ( ( ph -> -. ps ) <-> -. ( ph /\ ps ) ) $= ? $.
iman $p |- ( ( ph -> ps ) <-> -. ( ph /\ -. ps ) ) $= ? $.
pm3.24 $p |- -. ( ph /\ -. ph ) $= ? $.
annim $p |- ( ( ph /\ -. ps ) <-> -. ( ph -> ps ) ) $= ? $.
pm4.61 $p |- ( -. ( ph -> ps ) <-> ( ph /\ -. ps ) ) $= ? $.
pm4.65 $p |- ( -. ( -. ph -> ps ) <-> ( -. ph /\ -. ps ) ) $= ? $.
${
impd.1 $e |- ( ph -> ( ps -> ( ch -> th ) ) ) $.
impd $p |- ( ph -> ( ( ps /\ ch ) -> th ) ) $= ? $.
$}
${
ex.1 $e |- ( ( ph /\ ps ) -> ch ) $.
ex $p |- ( ph -> ( ps -> ch ) ) $= ? $.
$}
pm3.3 $p |- ( ( ( ph /\ ps ) -> ch ) -> ( ph -> ( ps -> ch ) ) ) $= ? $.
pm3.31 $p |- ( ( ph -> ( ps -> ch ) ) -> ( ( ph /\ ps ) -> ch ) ) $= ? $.
impexp $p |- ( ( ( ph /\ ps ) -> ch ) <-> ( ph -> ( ps -> ch ) ) ) $= ? $.
pm3.22 $p |- ( ( ph /\ ps ) -> ( ps /\ ph ) ) $= ? $.
ancom $p |- ( ( ph /\ ps ) <-> ( ps /\ ph ) ) $= ? $.
ancomst $p |- ( ( ( ph /\ ps ) -> ch ) <-> ( ( ps /\ ph ) -> ch ) ) $= ? $.
anass $p |- ( ( ( ph /\ ps ) /\ ch ) <-> ( ph /\ ( ps /\ ch ) ) ) $= ? $.
pm3.2 $p |- ( ph -> ( ps -> ( ph /\ ps ) ) ) $= ? $.
pm3.21 $p |- ( ph -> ( ps -> ( ps /\ ph ) ) ) $= ? $.
pm3.43i $p |- ( ( ph -> ps ) -> ( ( ph -> ch ) -> ( ph -> ( ps /\ ch ) ) ) ) $= ? $.
pm3.43 $p |- ( ( ( ph -> ps ) /\ ( ph -> ch ) ) -> ( ph -> ( ps /\ ch ) ) ) $= ? $.
dfbi2 $p |- ( ( ph <-> ps ) <-> ( ( ph -> ps ) /\ ( ps -> ph ) ) ) $= ? $.
dfbi $p |- ( ( ( ph <-> ps ) -> ( ( ph -> ps ) /\ ( ps -> ph ) ) ) /\ ( ( ( ph -> ps ) /\ ( ps -> ph ) ) -> ( ph <-> ps ) ) ) $= ? $.
${
adantr.1 $e |- ( ph -> ps ) $.
adantr $p |- ( ( ph /\ ch ) -> ps ) $= ? $.
$}
simpl $p |- ( ( ph /\ ps ) -> ph ) $= ? $.
simpr $p |- ( ( ph /\ ps ) -> ps ) $= ? $.
pm3.41 $p |- ( ( ph -> ch ) -> ( ( ph /\ ps ) -> ch ) ) $= ? $.
pm3.42 $p |- ( ( ps -> ch ) -> ( ( ph /\ ps ) -> ch ) ) $= ? $.
simplbi2comt $p |- ( ( ph <-> ( ps /\ ch ) ) -> ( ch -> ( ps -> ph ) ) ) $= ? $.
jcab $p |- ( ( ph -> ( ps /\ ch ) ) <-> ( ( ph -> ps ) /\ ( ph -> ch ) ) ) $= ? $.
pm4.76 $p |- ( ( ( ph -> ps ) /\ ( ph -> ch ) ) <-> ( ph -> ( ps /\ ch ) ) ) $= ? $.
iba $p |- ( ph -> ( ps <-> ( ps /\ ph ) ) ) $= ? $.
ibar $p |- ( ph -> ( ps <-> ( ph /\ ps ) ) ) $= ? $.
pm5.44 $p |- ( ( ph -> ps ) -> ( ( ph -> ch ) <-> ( ph -> ( ps /\ ch ) ) ) ) $= ? $.
pm5.42 $p |- ( ( ph -> ( ps -> ch ) ) <-> ( ph -> ( ps -> ( ph /\ ch ) ) ) ) $= ? $.
ancl $p |- ( ( ph -> ps ) -> ( ph -> ( ph /\ ps ) ) ) $= ? $.
anclb $p |- ( ( ph -> ps ) <-> ( ph -> ( ph /\ ps ) ) ) $= ? $.
ancr $p |- ( ( ph -> ps ) -> ( ph -> ( ps /\ ph ) ) ) $= ? $.
ancrb $p |- ( ( ph -> ps ) <-> ( ph -> ( ps /\ ph ) ) ) $= ? $.
anc2l $p |- ( ( ph -> ( ps -> ch ) ) -> ( ph -> ( ps -> ( ph /\ ch ) ) ) ) $= ? $.
anc2r $p |- ( ( ph -> ( ps -> ch ) ) -> ( ph -> ( ps -> ( ch /\ ph ) ) ) ) $= ? $.
pm4.71 $p |- ( ( ph -> ps ) <-> ( ph <-> ( ph /\ ps ) ) ) $= ? $.
pm4.71r $p |- ( ( ph -> ps ) <-> ( ph <-> ( ps /\ ph ) ) ) $= ? $.
pm4.24 $p |- ( ph <-> ( ph /\ ph ) ) $= ? $.
anidm $p |- ( ( ph /\ ph ) <-> ph ) $= ? $.
anidmdbi $p |- ( ( ph -> ( ps /\ ps ) ) <-> ( ph -> ps ) ) $= ? $.
imdistan $p |- ( ( ph -> ( ps -> ch ) ) <-> ( ( ph /\ ps ) -> ( ph /\ ch ) ) ) $= ? $.
pm5.3 $p |- ( ( ( ph /\ ps ) -> ch ) <-> ( ( ph /\ ps ) -> ( ph /\ ch ) ) ) $= ? $.
pm5.32 $p |- ( ( ph -> ( ps <-> ch ) ) <-> ( ( ph /\ ps ) <-> ( ph /\ ch ) ) ) $= ? $.
pm3.45 $p |- ( ( ph -> ps ) -> ( ( ph /\ ch ) -> ( ps /\ ch ) ) ) $= ? $.
anbi1 $p |- ( ( ph <-> ps ) -> ( ( ph /\ ch ) <-> ( ps /\ ch ) ) ) $= ? $.
anbi2 $p |- ( ( ph <-> ps ) -> ( ( ch /\ ph ) <-> ( ch /\ ps ) ) ) $= ? $.
an2anr $p |- ( ( ( ph /\ ps ) /\ ( ch /\ th ) ) <-> ( ( ps /\ ph ) /\ ( th /\ ch ) ) ) $= ? $.
pm4.38 $p |- ( ( ( ph <-> ch ) /\ ( ps <-> th ) ) -> ( ( ph /\ ps ) <-> ( ch /\ th ) ) ) $= ? $.
an21 $p |- ( ( ( ph /\ ps ) /\ ch ) <-> ( ps /\ ( ph /\ ch ) ) ) $= ? $.
an12 $p |- ( ( ph /\ ( ps /\ ch ) ) <-> ( ps /\ ( ph /\ ch ) ) ) $= ? $.
an32 $p |- ( ( ( ph /\ ps ) /\ ch ) <-> ( ( ph /\ ch ) /\ ps ) ) $= ? $.
an13 $p |- ( ( ph /\ ( ps /\ ch ) ) <-> ( ch /\ ( ps /\ ph ) ) ) $= ? $.
an31 $p |- ( ( ( ph /\ ps ) /\ ch ) <-> ( ( ch /\ ps ) /\ ph ) ) $= ? $.
an4 $p |- ( ( ( ph /\ ps ) /\ ( ch /\ th ) ) <-> ( ( ph /\ ch ) /\ ( ps /\ th ) ) ) $= ? $.
an42 $p |- ( ( ( ph /\ ps ) /\ ( ch /\ th ) ) <-> ( ( ph /\ ch ) /\ ( th /\ ps ) ) ) $= ? $.
an43 $p |- ( ( ( ph /\ ps ) /\ ( ch /\ th ) ) <-> ( ( ph /\ th ) /\ ( ps /\ ch ) ) ) $= ? $.
an3 $p |- ( ( ( ph /\ ps ) /\ ( ch /\ th ) ) -> ( ph /\ th ) ) $= ? $.
anabs1 $p |- ( ( ( ph /\ ps ) /\ ph ) <-> ( ph /\ ps ) ) $= ? $.
anabs5 $p |- ( ( ph /\ ( ph /\ ps ) ) <-> ( ph /\ ps ) ) $= ? $.
anabs7 $p |- ( ( ps /\ ( ph /\ ps ) ) <-> ( ph /\ ps ) ) $= ? $.
anandi $p |- ( ( ph /\ ( ps /\ ch ) ) <-> ( ( ph /\ ps ) /\ ( ph /\ ch ) ) ) $= ? $.
anandir $p |- ( ( ( ph /\ ps ) /\ ch ) <-> ( ( ph /\ ch ) /\ ( ps /\ ch ) ) ) $= ? $.
pm3.33 $p |- ( ( ( ph -> ps ) /\ ( ps -> ch ) ) -> ( ph -> ch ) ) $= ? $.
pm3.34 $p |- ( ( ( ps -> ch ) /\ ( ph -> ps ) ) -> ( ph -> ch ) ) $= ? $.
simpll $p |- ( ( ( ph /\ ps ) /\ ch ) -> ph ) $= ? $.
simplr $p |- ( ( ( ph /\ ps ) /\ ch ) -> ps ) $= ? $.
simprl $p |- ( ( ph /\ ( ps /\ ch ) ) -> ps ) $= ? $.
simprr $p |- ( ( ph /\ ( ps /\ ch ) ) -> ch ) $= ? $.
simplll $p |- ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) -> ph ) $= ? $.
simpllr $p |- ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) -> ps ) $= ? $.
simplrl $p |- ( ( ( ph /\ ( ps /\ ch ) ) /\ th ) -> ps ) $= ? $.
simplrr $p |- ( ( ( ph /\ ( ps /\ ch ) ) /\ th ) -> ch ) $= ? $.
simprll $p |- ( ( ph /\ ( ( ps /\ ch ) /\ th ) ) -> ps ) $= ? $.
simprlr $p |- ( ( ph /\ ( ( ps /\ ch ) /\ th ) ) -> ch ) $= ? $.
simprrl $p |- ( ( ph /\ ( ps /\ ( ch /\ th ) ) ) -> ch ) $= ? $.
simprrr $p |- ( ( ph /\ ( ps /\ ( ch /\ th ) ) ) -> th ) $= ? $.
simp-4l $p |- ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) -> ph ) $= ? $.
simp-4r $p |- ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) -> ps ) $= ? $.
simp-5l $p |- ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) -> ph ) $= ? $.
simp-5r $p |- ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) -> ps ) $= ? $.
simp-6l $p |- ( ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) /\ ze ) -> ph ) $= ? $.
simp-6r $p |- ( ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) /\ ze ) -> ps ) $= ? $.
simp-7l $p |- ( ( ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) /\ ze ) /\ si ) -> ph ) $= ? $.
simp-7r $p |- ( ( ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) /\ ze ) /\ si ) -> ps ) $= ? $.
simp-8l $p |- ( ( ( ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) /\ ze ) /\ si ) /\ rh ) -> ph ) $= ? $.
simp-8r $p |- ( ( ( ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) /\ ze ) /\ si ) /\ rh ) -> ps ) $= ? $.
simp-9l $p |- ( ( ( ( ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) /\ ze ) /\ si ) /\ rh ) /\ mu ) -> ph ) $= ? $.
simp-9r $p |- ( ( ( ( ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) /\ ze ) /\ si ) /\ rh ) /\ mu ) -> ps ) $= ? $.
simp-10l $p |- ( ( ( ( ( ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) /\ ze ) /\ si ) /\ rh ) /\ mu ) /\ la ) -> ph ) $= ? $.
simp-10r $p |- ( ( ( ( ( ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) /\ ze ) /\ si ) /\ rh ) /\ mu ) /\ la ) -> ps ) $= ? $.
simp-11l $p |- ( ( ( ( ( ( ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) /\ ze ) /\ si ) /\ rh ) /\ mu ) /\ la ) /\ ka ) -> ph ) $= ? $.
simp-11r $p |- ( ( ( ( ( ( ( ( ( ( ( ( ph /\ ps ) /\ ch ) /\ th ) /\ ta ) /\ et ) /\ ze ) /\ si ) /\ rh ) /\ mu ) /\ la ) /\ ka ) -> ps ) $= ? $.
pm3.35 $p |- ( ( ph /\ ( ph -> ps ) ) -> ps ) $= ? $.
bitr $p |- ( ( ( ph <-> ps ) /\ ( ps <-> ch ) ) -> ( ph <-> ch ) ) $= ? $.
biantr $p |- ( ( ( ph <-> ps ) /\ ( ch <-> ps ) ) -> ( ph <-> ch ) ) $= ? $.
pm4.14 $p |- ( ( ( ph /\ ps ) -> ch ) <-> ( ( ph /\ -. ch ) -> -. ps ) ) $= ? $.
pm3.37 $p |- ( ( ( ph /\ ps ) -> ch ) -> ( ( ph /\ -. ch ) -> -. ps ) ) $= ? $.
anim12 $p |- ( ( ( ph -> ps ) /\ ( ch -> th ) ) -> ( ( ph /\ ch ) -> ( ps /\ th ) ) ) $= ? $.
pm3.4 $p |- ( ( ph /\ ps ) -> ( ph -> ps ) ) $= ? $.
biadan $p |- ( ( ph -> ps ) <-> ( ( ps -> ( ph <-> ch ) ) <-> ( ph <-> ( ps /\ ch ) ) ) ) $= ? $.
pm5.1 $p |- ( ( ph /\ ps ) -> ( ph <-> ps ) ) $= ? $.
pm5.21 $p |- ( ( -. ph /\ -. ps ) -> ( ph <-> ps ) ) $= ? $.
pm5.35 $p |- ( ( ( ph -> ps ) /\ ( ph -> ch ) ) -> ( ph -> ( ps <-> ch ) ) ) $= ? $.
abai $p |- ( ( ph /\ ps ) <-> ( ph /\ ( ph -> ps ) ) ) $= ? $.
pm4.45im $p |- ( ph <-> ( ph /\ ( ps -> ph ) ) ) $= ? $.
impimprbi $p |- ( ( ph <-> ps ) <-> ( ( ph -> ps ) <-> ( ps -> ph ) ) ) $= ? $.
nan $p |- ( ( ph -> -. ( ps /\ ch ) ) <-> ( ( ph /\ ps ) -> -. ch ) ) $= ? $.
pm5.31 $p |- ( ( ch /\ ( ph -> ps ) ) -> ( ph -> ( ps /\ ch ) ) ) $= ? $.
pm5.31r $p |- ( ( ch /\ ( ph -> ps ) ) -> ( ph -> ( ch /\ ps ) ) ) $= ? $.
pm4.15 $p |- ( ( ( ph /\ ps ) -> -. ch ) <-> ( ( ps /\ ch ) -> -. ph ) ) $= ? $.
pm5.36 $p |- ( ( ph /\ ( ph <-> ps ) ) <-> ( ps /\ ( ph <-> ps ) ) ) $= ? $.
annotanannot $p |- ( ( ph /\ -. ( ph /\ ps ) ) <-> ( ph /\ -. ps ) ) $= ? $.
pm5.33 $p |- ( ( ph /\ ( ps -> ch ) ) <-> ( ph /\ ( ( ph /\ ps ) -> ch ) ) ) $= ? $.
pm4.87 $p |- ( ( ( ( ( ph /\ ps ) -> ch ) <-> ( ph -> ( ps -> ch ) ) ) /\ ( ( ph -> ( ps -> ch ) ) <-> ( ps -> ( ph -> ch ) ) ) ) /\ ( ( ps -> ( ph -> ch ) ) <-> ( ( ps /\ ph ) -> ch ) ) ) $= ? $.
bimsc1 $p |- ( ( ( ph -> ps ) /\ ( ch <-> ( ps /\ ph ) ) ) -> ( ch <-> ph ) ) $= ? $.
$c \/ $.
wo $a wff ( ph \/ ps ) $.
df-or $a |- ( ( ph \/ ps ) <-> ( -. ph -> ps ) ) $.
pm4.64 $p |- ( ( -. ph -> ps ) <-> ( ph \/ ps ) ) $= ? $.
pm4.66 $p |- ( ( -. ph -> -. ps ) <-> ( ph \/ -. ps ) ) $= ? $.
pm2.53 $p |- ( ( ph \/ ps ) -> ( -. ph -> ps ) ) $= ? $.
pm2.54 $p |- ( ( -. ph -> ps ) -> ( ph \/ ps ) ) $= ? $.
imor $p |- ( ( ph -> ps ) <-> ( -. ph \/ ps ) ) $= ? $.
pm4.62 $p |- ( ( ph -> -. ps ) <-> ( -. ph \/ -. ps ) ) $= ? $.
${
jaod.1 $e |- ( ph -> ( ps -> ch ) ) $.
jaod.2 $e |- ( ph -> ( th -> ch ) ) $.
jaod $p |- ( ph -> ( ( ps \/ th ) -> ch ) ) $= ? $.
jaod.3 $e |- ( ph -> ( ps \/ th ) ) $.
$}
orc $p |- ( ph -> ( ph \/ ps ) ) $= ? $.
olc $p |- ( ph -> ( ps \/ ph ) ) $= ? $.
pm1.4 $p |- ( ( ph \/ ps ) -> ( ps \/ ph ) ) $= ? $.
orcom $p |- ( ( ph \/ ps ) <-> ( ps \/ ph ) ) $= ? $.
pm2.45 $p |- ( -. ( ph \/ ps ) -> -. ph ) $= ? $.
pm2.46 $p |- ( -. ( ph \/ ps ) -> -. ps ) $= ? $.
pm2.47 $p |- ( -. ( ph \/ ps ) -> ( -. ph \/ ps ) ) $= ? $.
pm2.48 $p |- ( -. ( ph \/ ps ) -> ( ph \/ -. ps ) ) $= ? $.
pm2.49 $p |- ( -. ( ph \/ ps ) -> ( -. ph \/ -. ps ) ) $= ? $.
norbi $p |- ( -. ( ph \/ ps ) -> ( ph <-> ps ) ) $= ? $.
nbior $p |- ( -. ( ph <-> ps ) -> ( ph \/ ps ) ) $= ? $.
orel1 $p |- ( -. ph -> ( ( ph \/ ps ) -> ps ) ) $= ? $.
pm2.25 $p |- ( ph \/ ( ( ph \/ ps ) -> ps ) ) $= ? $.
orel2 $p |- ( -. ph -> ( ( ps \/ ph ) -> ps ) ) $= ? $.
pm2.67-2 $p |- ( ( ( ph \/ ch ) -> ps ) -> ( ph -> ps ) ) $= ? $.
pm2.67 $p |- ( ( ( ph \/ ps ) -> ps ) -> ( ph -> ps ) ) $= ? $.
curryax $p |- ( ph \/ ( ph -> ps ) ) $= ? $.
exmid $p |- ( ph \/ -. ph ) $= ? $.
exmidd $p |- ( ph -> ( ps \/ -. ps ) ) $= ? $.
pm2.1 $p |- ( -. ph \/ ph ) $= ? $.
pm2.13 $p |- ( ph \/ -. -. -. ph ) $= ? $.
pm2.621 $p |- ( ( ph -> ps ) -> ( ( ph \/ ps ) -> ps ) ) $= ? $.
pm2.62 $p |- ( ( ph \/ ps ) -> ( ( ph -> ps ) -> ps ) ) $= ? $.
pm2.68 $p |- ( ( ( ph -> ps ) -> ps ) -> ( ph \/ ps ) ) $= ? $.
dfor2 $p |- ( ( ph \/ ps ) <-> ( ( ph -> ps ) -> ps ) ) $= ? $.
pm2.07 $p |- ( ph -> ( ph \/ ph ) ) $= ? $.
pm1.2 $p |- ( ( ph \/ ph ) -> ph ) $= ? $.
oridm $p |- ( ( ph \/ ph ) <-> ph ) $= ? $.
pm4.25 $p |- ( ph <-> ( ph \/ ph ) ) $= ? $.
pm2.4 $p |- ( ( ph \/ ( ph \/ ps ) ) -> ( ph \/ ps ) ) $= ? $.
pm2.41 $p |- ( ( ps \/ ( ph \/ ps ) ) -> ( ph \/ ps ) ) $= ? $.
orbi1 $p |- ( ( ph <-> ps ) -> ( ( ph \/ ch ) <-> ( ps \/ ch ) ) ) $= ? $.
pm1.5 $p |- ( ( ph \/ ( ps \/ ch ) ) -> ( ps \/ ( ph \/ ch ) ) ) $= ? $.
or12 $p |- ( ( ph \/ ( ps \/ ch ) ) <-> ( ps \/ ( ph \/ ch ) ) ) $= ? $.
orass $p |- ( ( ( ph \/ ps ) \/ ch ) <-> ( ph \/ ( ps \/ ch ) ) ) $= ? $.
pm2.31 $p |- ( ( ph \/ ( ps \/ ch ) ) -> ( ( ph \/ ps ) \/ ch ) ) $= ? $.
pm2.32 $p |- ( ( ( ph \/ ps ) \/ ch ) -> ( ph \/ ( ps \/ ch ) ) ) $= ? $.
pm2.3 $p |- ( ( ph \/ ( ps \/ ch ) ) -> ( ph \/ ( ch \/ ps ) ) ) $= ? $.
or32 $p |- ( ( ( ph \/ ps ) \/ ch ) <-> ( ( ph \/ ch ) \/ ps ) ) $= ? $.
or4 $p |- ( ( ( ph \/ ps ) \/ ( ch \/ th ) ) <-> ( ( ph \/ ch ) \/ ( ps \/ th ) ) ) $= ? $.
or42 $p |- ( ( ( ph \/ ps ) \/ ( ch \/ th ) ) <-> ( ( ph \/ ch ) \/ ( th \/ ps ) ) ) $= ? $.
orordi $p |- ( ( ph \/ ( ps \/ ch ) ) <-> ( ( ph \/ ps ) \/ ( ph \/ ch ) ) ) $= ? $.
orordir $p |- ( ( ( ph \/ ps ) \/ ch ) <-> ( ( ph \/ ch ) \/ ( ps \/ ch ) ) ) $= ? $.
orimdi $p |- ( ( ph \/ ( ps -> ch ) ) <-> ( ( ph \/ ps ) -> ( ph \/ ch ) ) ) $= ? $.
pm2.76 $p |- ( ( ph \/ ( ps -> ch ) ) -> ( ( ph \/ ps ) -> ( ph \/ ch ) ) ) $= ? $.
pm2.85 $p |- ( ( ( ph \/ ps ) -> ( ph \/ ch ) ) -> ( ph \/ ( ps -> ch ) ) ) $= ? $.
pm2.75 $p |- ( ( ph \/ ps ) -> ( ( ph \/ ( ps -> ch ) ) -> ( ph \/ ch ) ) ) $= ? $.
pm4.78 $p |- ( ( ( ph -> ps ) \/ ( ph -> ch ) ) <-> ( ph -> ( ps \/ ch ) ) ) $= ? $.
biort $p |- ( ph -> ( ph <-> ( ph \/ ps ) ) ) $= ? $.
biorf $p |- ( -. ph -> ( ps <-> ( ph \/ ps ) ) ) $= ? $.
biortn $p |- ( ph -> ( ps <-> ( -. ph \/ ps ) ) ) $= ? $.
pm2.26 $p |- ( -. ph \/ ( ( ph -> ps ) -> ps ) ) $= ? $.
pm2.63 $p |- ( ( ph \/ ps ) -> ( ( -. ph \/ ps ) -> ps ) ) $= ? $.
pm2.64 $p |- ( ( ph \/ ps ) -> ( ( ph \/ -. ps ) -> ph ) ) $= ? $.
pm2.42 $p |- ( ( -. ph \/ ( ph -> ps ) ) -> ( ph -> ps ) ) $= ? $.
pm5.11g $p |- ( ( ph -> ps ) \/ ( -. ph -> ch ) ) $= ? $.
pm5.11 $p |- ( ( ph -> ps ) \/ ( -. ph -> ps ) ) $= ? $.
pm5.12 $p |- ( ( ph -> ps ) \/ ( ph -> -. ps ) ) $= ? $.
pm5.14 $p |- ( ( ph -> ps ) \/ ( ps -> ch ) ) $= ? $.
pm5.13 $p |- ( ( ph -> ps ) \/ ( ps -> ph ) ) $= ? $.
pm5.55 $p |- ( ( ( ph \/ ps ) <-> ph ) \/ ( ( ph \/ ps ) <-> ps ) ) $= ? $.
pm4.72 $p |- ( ( ph -> ps ) <-> ( ps <-> ( ph \/ ps ) ) ) $= ? $.
imimorb $p |- ( ( ( ps -> ch ) -> ( ph -> ch ) ) <-> ( ph -> ( ps \/ ch ) ) ) $= ? $.
oibabs $p |- ( ( ( ph \/ ps ) -> ( ph <-> ps ) ) <-> ( ph <-> ps ) ) $= ? $.
orbidi $p |- ( ( ph \/ ( ps <-> ch ) ) <-> ( ( ph \/ ps ) <-> ( ph \/ ch ) ) ) $= ? $.
pm5.7 $p |- ( ( ( ph \/ ch ) <-> ( ps \/ ch ) ) <-> ( ch \/ ( ph <-> ps ) ) ) $= ? $.
pm3.44 $p |- ( ( ( ps -> ph ) /\ ( ch -> ph ) ) -> ( ( ps \/ ch ) -> ph ) ) $= ? $.
jao $p |- ( ( ph -> ps ) -> ( ( ch -> ps ) -> ( ( ph \/ ch ) -> ps ) ) ) $= ? $.
jaob $p |- ( ( ( ph \/ ch ) -> ps ) <-> ( ( ph -> ps ) /\ ( ch -> ps ) ) ) $= ? $.
pm4.77 $p |- ( ( ( ps -> ph ) /\ ( ch -> ph ) ) <-> ( ( ps \/ ch ) -> ph ) ) $= ? $.
pm3.48 $p |- ( ( ( ph -> ps ) /\ ( ch -> th ) ) -> ( ( ph \/ ch ) -> ( ps \/ th ) ) ) $= ? $.
orim2 $p |- ( ( ps -> ch ) -> ( ( ph \/ ps ) -> ( ph \/ ch ) ) ) $= ? $.
pm2.38 $p |- ( ( ps -> ch ) -> ( ( ps \/ ph ) -> ( ch \/ ph ) ) ) $= ? $.
pm2.36 $p |- ( ( ps -> ch ) -> ( ( ph \/ ps ) -> ( ch \/ ph ) ) ) $= ? $.
pm2.37 $p |- ( ( ps -> ch ) -> ( ( ps \/ ph ) -> ( ph \/ ch ) ) ) $= ? $.
pm2.81 $p |- ( ( ps -> ( ch -> th ) ) -> ( ( ph \/ ps ) -> ( ( ph \/ ch ) -> ( ph \/ th ) ) ) ) $= ? $.
pm2.8 $p |- ( ( ph \/ ps ) -> ( ( -. ps \/ ch ) -> ( ph \/ ch ) ) ) $= ? $.
pm2.73 $p |- ( ( ph -> ps ) -> ( ( ( ph \/ ps ) \/ ch ) -> ( ps \/ ch ) ) ) $= ? $.
pm2.74 $p |- ( ( ps -> ph ) -> ( ( ( ph \/ ps ) \/ ch ) -> ( ph \/ ch ) ) ) $= ? $.
pm2.82 $p |- ( ( ( ph \/ ps ) \/ ch ) -> ( ( ( ph \/ -. ch ) \/ th ) -> ( ( ph \/ ps ) \/ th ) ) ) $= ? $.
pm4.39 $p |- ( ( ( ph <-> ch ) /\ ( ps <-> th ) ) -> ( ( ph \/ ps ) <-> ( ch \/ th ) ) ) $= ? $.
animorl $p |- ( ( ph /\ ps ) -> ( ph \/ ch ) ) $= ? $.
animorr $p |- ( ( ph /\ ps ) -> ( ch \/ ps ) ) $= ? $.
animorlr $p |- ( ( ph /\ ps ) -> ( ch \/ ph ) ) $= ? $.
animorrl $p |- ( ( ph /\ ps ) -> ( ps \/ ch ) ) $= ? $.
ianor $p |- ( -. ( ph /\ ps ) <-> ( -. ph \/ -. ps ) ) $= ? $.
anor $p |- ( ( ph /\ ps ) <-> -. ( -. ph \/ -. ps ) ) $= ? $.
ioran $p |- ( -. ( ph \/ ps ) <-> ( -. ph /\ -. ps ) ) $= ? $.
pm4.52 $p |- ( ( ph /\ -. ps ) <-> -. ( -. ph \/ ps ) ) $= ? $.
pm4.53 $p |- ( -. ( ph /\ -. ps ) <-> ( -. ph \/ ps ) ) $= ? $.
pm4.54 $p |- ( ( -. ph /\ ps ) <-> -. ( ph \/ -. ps ) ) $= ? $.
pm4.55 $p |- ( -. ( -. ph /\ ps ) <-> ( ph \/ -. ps ) ) $= ? $.
pm4.56 $p |- ( ( -. ph /\ -. ps ) <-> -. ( ph \/ ps ) ) $= ? $.
oran $p |- ( ( ph \/ ps ) <-> -. ( -. ph /\ -. ps ) ) $= ? $.
pm4.57 $p |- ( -. ( -. ph /\ -. ps ) <-> ( ph \/ ps ) ) $= ? $.
pm3.1 $p |- ( ( ph /\ ps ) -> -. ( -. ph \/ -. ps ) ) $= ? $.
pm3.11 $p |- ( -. ( -. ph \/ -. ps ) -> ( ph /\ ps ) ) $= ? $.
pm3.12 $p |- ( ( -. ph \/ -. ps ) \/ ( ph /\ ps ) ) $= ? $.
pm3.13 $p |- ( -. ( ph /\ ps ) -> ( -. ph \/ -. ps ) ) $= ? $.
pm3.14 $p |- ( ( -. ph \/ -. ps ) -> -. ( ph /\ ps ) ) $= ? $.
pm4.44 $p |- ( ph <-> ( ph \/ ( ph /\ ps ) ) ) $= ? $.
pm4.45 $p |- ( ph <-> ( ph /\ ( ph \/ ps ) ) ) $= ? $.
orabs $p |- ( ph <-> ( ( ph \/ ps ) /\ ph ) ) $= ? $.
oranabs $p |- ( ( ( ph \/ -. ps ) /\ ps ) <-> ( ph /\ ps ) ) $= ? $.
pm5.61 $p |- ( ( ( ph \/ ps ) /\ -. ps ) <-> ( ph /\ -. ps ) ) $= ? $.
pm5.6 $p |- ( ( ( ph /\ -. ps ) -> ch ) <-> ( ph -> ( ps \/ ch ) ) ) $= ? $.
pm4.79 $p |- ( ( ( ps -> ph ) \/ ( ch -> ph ) ) <-> ( ( ps /\ ch ) -> ph ) ) $= ? $.
pm5.53 $p |- ( ( ( ( ph \/ ps ) \/ ch ) -> th ) <-> ( ( ( ph -> th ) /\ ( ps -> th ) ) /\ ( ch -> th ) ) ) $= ? $.
ordi $p |- ( ( ph \/ ( ps /\ ch ) ) <-> ( ( ph \/ ps ) /\ ( ph \/ ch ) ) ) $= ? $.
ordir $p |- ( ( ( ph /\ ps ) \/ ch ) <-> ( ( ph \/ ch ) /\ ( ps \/ ch ) ) ) $= ? $.
andi $p |- ( ( ph /\ ( ps \/ ch ) ) <-> ( ( ph /\ ps ) \/ ( ph /\ ch ) ) ) $= ? $.
andir $p |- ( ( ( ph \/ ps ) /\ ch ) <-> ( ( ph /\ ch ) \/ ( ps /\ ch ) ) ) $= ? $.
orddi $p |- ( ( ( ph /\ ps ) \/ ( ch /\ th ) ) <-> ( ( ( ph \/ ch ) /\ ( ph \/ th ) ) /\ ( ( ps \/ ch ) /\ ( ps \/ th ) ) ) ) $= ? $.
anddi $p |- ( ( ( ph \/ ps ) /\ ( ch \/ th ) ) <-> ( ( ( ph /\ ch ) \/ ( ph /\ th ) ) \/ ( ( ps /\ ch ) \/ ( ps /\ th ) ) ) ) $= ? $.
pm5.17 $p |- ( ( ( ph \/ ps ) /\ -. ( ph /\ ps ) ) <-> ( ph <-> -. ps ) ) $= ? $.
pm5.15 $p |- ( ( ph <-> ps ) \/ ( ph <-> -. ps ) ) $= ? $.
pm5.16 $p |- -. ( ( ph <-> ps ) /\ ( ph <-> -. ps ) ) $= ? $.
xor $p |- ( -. ( ph <-> ps ) <-> ( ( ph /\ -. ps ) \/ ( ps /\ -. ph ) ) ) $= ? $.
nbi2 $p |- ( -. ( ph <-> ps ) <-> ( ( ph \/ ps ) /\ -. ( ph /\ ps ) ) ) $= ? $.
xordi $p |- ( ( ph /\ -. ( ps <-> ch ) ) <-> -. ( ( ph /\ ps ) <-> ( ph /\ ch ) ) ) $= ? $.
pm5.54 $p |- ( ( ( ph /\ ps ) <-> ph ) \/ ( ( ph /\ ps ) <-> ps ) ) $= ? $.
pm5.62 $p |- ( ( ( ph /\ ps ) \/ -. ps ) <-> ( ph \/ -. ps ) ) $= ? $.
pm5.63 $p |- ( ( ph \/ ps ) <-> ( ph \/ ( -. ph /\ ps ) ) ) $= ? $.
pm4.43 $p |- ( ph <-> ( ( ph \/ ps ) /\ ( ph \/ -. ps ) ) ) $= ? $.
pm4.82 $p |- ( ( ( ph -> ps ) /\ ( ph -> -. ps ) ) <-> -. ph ) $= ? $.
pm4.83 $p |- ( ( ( ph -> ps ) /\ ( -. ph -> ps ) ) <-> ps ) $= ? $.
pclem6 $p |- ( ( ph <-> ( ps /\ -. ph ) ) -> -. ps ) $= ? $.
bigolden $p |- ( ( ( ph /\ ps ) <-> ph ) <-> ( ps <-> ( ph \/ ps ) ) ) $= ? $.
pm5.71 $p |- ( ( ps -> -. ch ) -> ( ( ( ph \/ ps ) /\ ch ) <-> ( ph /\ ch ) ) ) $= ? $.
pm5.75 $p |- ( ( ( ch -> -. ps ) /\ ( ph <-> ( ps \/ ch ) ) ) -> ( ( ph /\ -. ps ) <-> ch ) ) $= ? $.
dedlem0a $p |- ( ph -> ( ps <-> ( ( ch -> ph ) -> ( ps /\ ph ) ) ) ) $= ? $.
dedlem0b $p |- ( -. ph -> ( ps <-> ( ( ps -> ph ) -> ( ch /\ ph ) ) ) ) $= ? $.
dedlema $p |- ( ph -> ( ps <-> ( ( ps /\ ph ) \/ ( ch /\ -. ph ) ) ) ) $= ? $.
dedlemb $p |- ( -. ph -> ( ch <-> ( ( ps /\ ph ) \/ ( ch /\ -. ph ) ) ) ) $= ? $.
cases2 $p |- ( ( ( ph /\ ps ) \/ ( -. ph /\ ch ) ) <-> ( ( ph -> ps ) /\ ( -. ph -> ch ) ) ) $= ? $.
dfbi3 $p |- ( ( ph <-> ps ) <-> ( ( ph /\ ps ) \/ ( -. ph /\ -. ps ) ) ) $= ? $.
pm5.24 $p |- ( -. ( ( ph /\ ps ) \/ ( -. ph /\ -. ps ) ) <-> ( ( ph /\ -. ps ) \/ ( ps /\ -. ph ) ) ) $= ? $.
4exmid $p |- ( ( ( ph /\ ps ) \/ ( -. ph /\ -. ps ) ) \/ ( ( ph /\ -. ps ) \/ ( ps /\ -. ph ) ) ) $= ? $.
consensus $p |- ( ( ( ( ph /\ ps ) \/ ( -. ph /\ ch ) ) \/ ( ps /\ ch ) ) <-> ( ( ph /\ ps ) \/ ( -. ph /\ ch ) ) ) $= ? $.
pm4.42 $p |- ( ph <-> ( ( ph /\ ps ) \/ ( ph /\ -. ps ) ) ) $= ? $.
prlem2 $p |- ( ( ( ph /\ ps ) \/ ( ch /\ th ) ) <-> ( ( ph \/ ch ) /\ ( ( ph /\ ps ) \/ ( ch /\ th ) ) ) ) $= ? $.
dn1 $p |- ( -. ( -. ( -. ( ph \/ ps ) \/ ch ) \/ -. ( ph \/ -. ( -. ch \/ -. ( ch \/ th ) ) ) ) <-> ch ) $= ? $.
bianir $p |- ( ( ph /\ ( ps <-> ph ) ) -> ps ) $= ? $.
ornld $p |- ( ph -> ( ( ( ph -> ( th \/ ta ) ) /\ -. th ) -> ta ) ) $= ? $.
$c , $.
$c if- $.
wif $a wff if- ( ph , ps , ch ) $.
df-ifp $a |- ( if- ( ph , ps , ch ) <-> ( ( ph /\ ps ) \/ ( -. ph /\ ch ) ) ) $.
dfifp2 $p |- ( if- ( ph , ps , ch ) <-> ( ( ph -> ps ) /\ ( -. ph -> ch ) ) ) $= ? $.
dfifp3 $p |- ( if- ( ph , ps , ch ) <-> ( ( ph -> ps ) /\ ( ph \/ ch ) ) ) $= ? $.
dfifp4 $p |- ( if- ( ph , ps , ch ) <-> ( ( -. ph \/ ps ) /\ ( ph \/ ch ) ) ) $= ? $.
dfifp5 $p |- ( if- ( ph , ps , ch ) <-> ( ( -. ph \/ ps ) /\ ( -. ph -> ch ) ) ) $= ? $.
dfifp6 $p |- ( if- ( ph , ps , ch ) <-> ( ( ph /\ ps ) \/ -. ( ch -> ph ) ) ) $= ? $.
dfifp7 $p |- ( if- ( ph , ps , ch ) <-> ( ( ch -> ph ) -> ( ph /\ ps ) ) ) $= ? $.
ifpdfbi $p |- ( ( ph <-> ps ) <-> if- ( ph , ps , -. ps ) ) $= ? $.
anifp $p |- ( ( ps /\ ch ) -> if- ( ph , ps , ch ) ) $= ? $.
ifpor $p |- ( if- ( ph , ps , ch ) -> ( ps \/ ch ) ) $= ? $.
ifpn $p |- ( if- ( ph , ps , ch ) <-> if- ( -. ph , ch , ps ) ) $= ? $.
ifptru $p |- ( ph -> ( if- ( ph , ps , ch ) <-> ps ) ) $= ? $.
ifpfal $p |- ( -. ph -> ( if- ( ph , ps , ch ) <-> ch ) ) $= ? $.
ifpid $p |- ( if- ( ph , ps , ps ) <-> ps ) $= ? $.
w3o $a wff ( ph \/ ps \/ ch ) $.
w3a $a wff ( ph /\ ps /\ ch ) $.
df-3or $a |- ( ( ph \/ ps \/ ch ) <-> ( ( ph \/ ps ) \/ ch ) ) $.
df-3an $a |- ( ( ph /\ ps /\ ch ) <-> ( ( ph /\ ps ) /\ ch ) ) $.
3orass $p |- ( ( ph \/ ps \/ ch ) <-> ( ph \/ ( ps \/ ch ) ) ) $= ? $.
3orel1 $p |- ( -. ph -> ( ( ph \/ ps \/ ch ) -> ( ps \/ ch ) ) ) $= ? $.
3orrot $p |- ( ( ph \/ ps \/ ch ) <-> ( ps \/ ch \/ ph ) ) $= ? $.
3orcoma $p |- ( ( ph \/ ps \/ ch ) <-> ( ps \/ ph \/ ch ) ) $= ? $.
3orcomb $p |- ( ( ph \/ ps \/ ch ) <-> ( ph \/ ch \/ ps ) ) $= ? $.
3anass $p |- ( ( ph /\ ps /\ ch ) <-> ( ph /\ ( ps /\ ch ) ) ) $= ? $.
3anan12 $p |- ( ( ph /\ ps /\ ch ) <-> ( ps /\ ( ph /\ ch ) ) ) $= ? $.
3anan32 $p |- ( ( ph /\ ps /\ ch ) <-> ( ( ph /\ ch ) /\ ps ) ) $= ? $.
3ancoma $p |- ( ( ph /\ ps /\ ch ) <-> ( ps /\ ph /\ ch ) ) $= ? $.
3ancomb $p |- ( ( ph /\ ps /\ ch ) <-> ( ph /\ ch /\ ps ) ) $= ? $.
3anrot $p |- ( ( ph /\ ps /\ ch ) <-> ( ps /\ ch /\ ph ) ) $= ? $.
3anrev $p |- ( ( ph /\ ps /\ ch ) <-> ( ch /\ ps /\ ph ) ) $= ? $.
anandi3 $p |- ( ( ph /\ ps /\ ch ) <-> ( ( ph /\ ps ) /\ ( ph /\ ch ) ) ) $= ? $.
anandi3r $p |- ( ( ph /\ ps /\ ch ) <-> ( ( ph /\ ps ) /\ ( ch /\ ps ) ) ) $= ? $.
3anidm $p |- ( ( ph /\ ph /\ ph ) <-> ph ) $= ? $.
3an4anass $p |- ( ( ( ph /\ ps /\ ch ) /\ th ) <-> ( ( ph /\ ps ) /\ ( ch /\ th ) ) ) $= ? $.
3ioran $p |- ( -. ( ph \/ ps \/ ch ) <-> ( -. ph /\ -. ps /\ -. ch ) ) $= ? $.
3ianor $p |- ( -. ( ph /\ ps /\ ch ) <-> ( -. ph \/ -. ps \/ -. ch ) ) $= ? $.
3anor $p |- ( ( ph /\ ps /\ ch ) <-> -. ( -. ph \/ -. ps \/ -. ch ) ) $= ? $.
3oran $p |- ( ( ph \/ ps \/ ch ) <-> -. ( -. ph /\ -. ps /\ -. ch ) ) $= ? $.
simp1 $p |- ( ( ph /\ ps /\ ch ) -> ph ) $= ? $.
simp2 $p |- ( ( ph /\ ps /\ ch ) -> ps ) $= ? $.
simp3 $p |- ( ( ph /\ ps /\ ch ) -> ch ) $= ? $.
3simpa $p |- ( ( ph /\ ps /\ ch ) -> ( ph /\ ps ) ) $= ? $.
3simpb $p |- ( ( ph /\ ps /\ ch ) -> ( ph /\ ch ) ) $= ? $.
3simpc $p |- ( ( ph /\ ps /\ ch ) -> ( ps /\ ch ) ) $= ? $.
simpl1 $p |- ( ( ( ph /\ ps /\ ch ) /\ th ) -> ph ) $= ? $.
simpl2 $p |- ( ( ( ph /\ ps /\ ch ) /\ th ) -> ps ) $= ? $.
simpl3 $p |- ( ( ( ph /\ ps /\ ch ) /\ th ) -> ch ) $= ? $.
simpr1 $p |- ( ( ph /\ ( ps /\ ch /\ th ) ) -> ps ) $= ? $.
simpr2 $p |- ( ( ph /\ ( ps /\ ch /\ th ) ) -> ch ) $= ? $.
simpr3 $p |- ( ( ph /\ ( ps /\ ch /\ th ) ) -> th ) $= ? $.
simp1l $p |- ( ( ( ph /\ ps ) /\ ch /\ th ) -> ph ) $= ? $.
simp1r $p |- ( ( ( ph /\ ps ) /\ ch /\ th ) -> ps ) $= ? $.
simp2l $p |- ( ( ph /\ ( ps /\ ch ) /\ th ) -> ps ) $= ? $.
simp2r $p |- ( ( ph /\ ( ps /\ ch ) /\ th ) -> ch ) $= ? $.
simp3l $p |- ( ( ph /\ ps /\ ( ch /\ th ) ) -> ch ) $= ? $.
simp3r $p |- ( ( ph /\ ps /\ ( ch /\ th ) ) -> th ) $= ? $.
simp11 $p |- ( ( ( ph /\ ps /\ ch ) /\ th /\ ta ) -> ph ) $= ? $.
simp12 $p |- ( ( ( ph /\ ps /\ ch ) /\ th /\ ta ) -> ps ) $= ? $.
simp13 $p |- ( ( ( ph /\ ps /\ ch ) /\ th /\ ta ) -> ch ) $= ? $.
simp21 $p |- ( ( ph /\ ( ps /\ ch /\ th ) /\ ta ) -> ps ) $= ? $.
simp22 $p |- ( ( ph /\ ( ps /\ ch /\ th ) /\ ta ) -> ch ) $= ? $.
simp23 $p |- ( ( ph /\ ( ps /\ ch /\ th ) /\ ta ) -> th ) $= ? $.
simp31 $p |- ( ( ph /\ ps /\ ( ch /\ th /\ ta ) ) -> ch ) $= ? $.
simp32 $p |- ( ( ph /\ ps /\ ( ch /\ th /\ ta ) ) -> th ) $= ? $.
simp33 $p |- ( ( ph /\ ps /\ ( ch /\ th /\ ta ) ) -> ta ) $= ? $.
simpll1 $p |- ( ( ( ( ph /\ ps /\ ch ) /\ th ) /\ ta ) -> ph ) $= ? $.
simpll2 $p |- ( ( ( ( ph /\ ps /\ ch ) /\ th ) /\ ta ) -> ps ) $= ? $.
simpll3 $p |- ( ( ( ( ph /\ ps /\ ch ) /\ th ) /\ ta ) -> ch ) $= ? $.
simplr1 $p |- ( ( ( th /\ ( ph /\ ps /\ ch ) ) /\ ta ) -> ph ) $= ? $.
simplr2 $p |- ( ( ( th /\ ( ph /\ ps /\ ch ) ) /\ ta ) -> ps ) $= ? $.
simplr3 $p |- ( ( ( th /\ ( ph /\ ps /\ ch ) ) /\ ta ) -> ch ) $= ? $.
simprl1 $p |- ( ( ta /\ ( ( ph /\ ps /\ ch ) /\ th ) ) -> ph ) $= ? $.
simprl2 $p |- ( ( ta /\ ( ( ph /\ ps /\ ch ) /\ th ) ) -> ps ) $= ? $.
simprl3 $p |- ( ( ta /\ ( ( ph /\ ps /\ ch ) /\ th ) ) -> ch ) $= ? $.
simprr1 $p |- ( ( ta /\ ( th /\ ( ph /\ ps /\ ch ) ) ) -> ph ) $= ? $.
simprr2 $p |- ( ( ta /\ ( th /\ ( ph /\ ps /\ ch ) ) ) -> ps ) $= ? $.
simprr3 $p |- ( ( ta /\ ( th /\ ( ph /\ ps /\ ch ) ) ) -> ch ) $= ? $.
simpl1l $p |- ( ( ( ( ph /\ ps ) /\ ch /\ th ) /\ ta ) -> ph ) $= ? $.
simpl1r $p |- ( ( ( ( ph /\ ps ) /\ ch /\ th ) /\ ta ) -> ps ) $= ? $.
simpl2l $p |- ( ( ( ch /\ ( ph /\ ps ) /\ th ) /\ ta ) -> ph ) $= ? $.
simpl2r $p |- ( ( ( ch /\ ( ph /\ ps ) /\ th ) /\ ta ) -> ps ) $= ? $.
simpl3l $p |- ( ( ( ch /\ th /\ ( ph /\ ps ) ) /\ ta ) -> ph ) $= ? $.
simpl3r $p |- ( ( ( ch /\ th /\ ( ph /\ ps ) ) /\ ta ) -> ps ) $= ? $.
simpr1l $p |- ( ( ta /\ ( ( ph /\ ps ) /\ ch /\ th ) ) -> ph ) $= ? $.
simpr1r $p |- ( ( ta /\ ( ( ph /\ ps ) /\ ch /\ th ) ) -> ps ) $= ? $.
simpr2l $p |- ( ( ta /\ ( ch /\ ( ph /\ ps ) /\ th ) ) -> ph ) $= ? $.
simpr2r $p |- ( ( ta /\ ( ch /\ ( ph /\ ps ) /\ th ) ) -> ps ) $= ? $.
simpr3l $p |- ( ( ta /\ ( ch /\ th /\ ( ph /\ ps ) ) ) -> ph ) $= ? $.
simpr3r $p |- ( ( ta /\ ( ch /\ th /\ ( ph /\ ps ) ) ) -> ps ) $= ? $.
simp1ll $p |- ( ( ( ( ph /\ ps ) /\ ch ) /\ th /\ ta ) -> ph ) $= ? $.
simp1lr $p |- ( ( ( ( ph /\ ps ) /\ ch ) /\ th /\ ta ) -> ps ) $= ? $.
simp1rl $p |- ( ( ( ch /\ ( ph /\ ps ) ) /\ th /\ ta ) -> ph ) $= ? $.
simp1rr $p |- ( ( ( ch /\ ( ph /\ ps ) ) /\ th /\ ta ) -> ps ) $= ? $.
simp2ll $p |- ( ( th /\ ( ( ph /\ ps ) /\ ch ) /\ ta ) -> ph ) $= ? $.
simp2lr $p |- ( ( th /\ ( ( ph /\ ps ) /\ ch ) /\ ta ) -> ps ) $= ? $.
simp2rl $p |- ( ( th /\ ( ch /\ ( ph /\ ps ) ) /\ ta ) -> ph ) $= ? $.
simp2rr $p |- ( ( th /\ ( ch /\ ( ph /\ ps ) ) /\ ta ) -> ps ) $= ? $.
simp3ll $p |- ( ( th /\ ta /\ ( ( ph /\ ps ) /\ ch ) ) -> ph ) $= ? $.
simp3lr $p |- ( ( th /\ ta /\ ( ( ph /\ ps ) /\ ch ) ) -> ps ) $= ? $.
simp3rl $p |- ( ( th /\ ta /\ ( ch /\ ( ph /\ ps ) ) ) -> ph ) $= ? $.
simp3rr $p |- ( ( th /\ ta /\ ( ch /\ ( ph /\ ps ) ) ) -> ps ) $= ? $.
simpl11 $p |- ( ( ( ( ph /\ ps /\ ch ) /\ th /\ ta ) /\ et ) -> ph ) $= ? $.
simpl12 $p |- ( ( ( ( ph /\ ps /\ ch ) /\ th /\ ta ) /\ et ) -> ps ) $= ? $.
simpl13 $p |- ( ( ( ( ph /\ ps /\ ch ) /\ th /\ ta ) /\ et ) -> ch ) $= ? $.
simpl21 $p |- ( ( ( th /\ ( ph /\ ps /\ ch ) /\ ta ) /\ et ) -> ph ) $= ? $.
simpl22 $p |- ( ( ( th /\ ( ph /\ ps /\ ch ) /\ ta ) /\ et ) -> ps ) $= ? $.
simpl23 $p |- ( ( ( th /\ ( ph /\ ps /\ ch ) /\ ta ) /\ et ) -> ch ) $= ? $.
simpl31 $p |- ( ( ( th /\ ta /\ ( ph /\ ps /\ ch ) ) /\ et ) -> ph ) $= ? $.
simpl32 $p |- ( ( ( th /\ ta /\ ( ph /\ ps /\ ch ) ) /\ et ) -> ps ) $= ? $.
simpl33 $p |- ( ( ( th /\ ta /\ ( ph /\ ps /\ ch ) ) /\ et ) -> ch ) $= ? $.
simpr11 $p |- ( ( et /\ ( ( ph /\ ps /\ ch ) /\ th /\ ta ) ) -> ph ) $= ? $.
simpr12 $p |- ( ( et /\ ( ( ph /\ ps /\ ch ) /\ th /\ ta ) ) -> ps ) $= ? $.
simpr13 $p |- ( ( et /\ ( ( ph /\ ps /\ ch ) /\ th /\ ta ) ) -> ch ) $= ? $.
simpr21 $p |- ( ( et /\ ( th /\ ( ph /\ ps /\ ch ) /\ ta ) ) -> ph ) $= ? $.
simpr22 $p |- ( ( et /\ ( th /\ ( ph /\ ps /\ ch ) /\ ta ) ) -> ps ) $= ? $.
simpr23 $p |- ( ( et /\ ( th /\ ( ph /\ ps /\ ch ) /\ ta ) ) -> ch ) $= ? $.
simpr31 $p |- ( ( et /\ ( th /\ ta /\ ( ph /\ ps /\ ch ) ) ) -> ph ) $= ? $.
simpr32 $p |- ( ( et /\ ( th /\ ta /\ ( ph /\ ps /\ ch ) ) ) -> ps ) $= ? $.
simpr33 $p |- ( ( et /\ ( th /\ ta /\ ( ph /\ ps /\ ch ) ) ) -> ch ) $= ? $.
simp1l1 $p |- ( ( ( ( ph /\ ps /\ ch ) /\ th ) /\ ta /\ et ) -> ph ) $= ? $.
simp1l2 $p |- ( ( ( ( ph /\ ps /\ ch ) /\ th ) /\ ta /\ et ) -> ps ) $= ? $.
simp1l3 $p |- ( ( ( ( ph /\ ps /\ ch ) /\ th ) /\ ta /\ et ) -> ch ) $= ? $.
simp1r1 $p |- ( ( ( th /\ ( ph /\ ps /\ ch ) ) /\ ta /\ et ) -> ph ) $= ? $.
simp1r2 $p |- ( ( ( th /\ ( ph /\ ps /\ ch ) ) /\ ta /\ et ) -> ps ) $= ? $.
simp1r3 $p |- ( ( ( th /\ ( ph /\ ps /\ ch ) ) /\ ta /\ et ) -> ch ) $= ? $.
simp2l1 $p |- ( ( ta /\ ( ( ph /\ ps /\ ch ) /\ th ) /\ et ) -> ph ) $= ? $.
simp2l2 $p |- ( ( ta /\ ( ( ph /\ ps /\ ch ) /\ th ) /\ et ) -> ps ) $= ? $.
simp2l3 $p |- ( ( ta /\ ( ( ph /\ ps /\ ch ) /\ th ) /\ et ) -> ch ) $= ? $.
simp2r1 $p |- ( ( ta /\ ( th /\ ( ph /\ ps /\ ch ) ) /\ et ) -> ph ) $= ? $.
simp2r2 $p |- ( ( ta /\ ( th /\ ( ph /\ ps /\ ch ) ) /\ et ) -> ps ) $= ? $.
simp2r3 $p |- ( ( ta /\ ( th /\ ( ph /\ ps /\ ch ) ) /\ et ) -> ch ) $= ? $.
simp3l1 $p |- ( ( ta /\ et /\ ( ( ph /\ ps /\ ch ) /\ th ) ) -> ph ) $= ? $.
simp3l2 $p |- ( ( ta /\ et /\ ( ( ph /\ ps /\ ch ) /\ th ) ) -> ps ) $= ? $.
simp3l3 $p |- ( ( ta /\ et /\ ( ( ph /\ ps /\ ch ) /\ th ) ) -> ch ) $= ? $.
simp3r1 $p |- ( ( ta /\ et /\ ( th /\ ( ph /\ ps /\ ch ) ) ) -> ph ) $= ? $.
simp3r2 $p |- ( ( ta /\ et /\ ( th /\ ( ph /\ ps /\ ch ) ) ) -> ps ) $= ? $.
simp3r3 $p |- ( ( ta /\ et /\ ( th /\ ( ph /\ ps /\ ch ) ) ) -> ch ) $= ? $.
simp11l $p |- ( ( ( ( ph /\ ps ) /\ ch /\ th ) /\ ta /\ et ) -> ph ) $= ? $.
simp11r $p |- ( ( ( ( ph /\ ps ) /\ ch /\ th ) /\ ta /\ et ) -> ps ) $= ? $.
simp12l $p |- ( ( ( ch /\ ( ph /\ ps ) /\ th ) /\ ta /\ et ) -> ph ) $= ? $.
simp12r $p |- ( ( ( ch /\ ( ph /\ ps ) /\ th ) /\ ta /\ et ) -> ps ) $= ? $.
simp13l $p |- ( ( ( ch /\ th /\ ( ph /\ ps ) ) /\ ta /\ et ) -> ph ) $= ? $.
simp13r $p |- ( ( ( ch /\ th /\ ( ph /\ ps ) ) /\ ta /\ et ) -> ps ) $= ? $.
simp21l $p |- ( ( ta /\ ( ( ph /\ ps ) /\ ch /\ th ) /\ et ) -> ph ) $= ? $.
simp21r $p |- ( ( ta /\ ( ( ph /\ ps ) /\ ch /\ th ) /\ et ) -> ps ) $= ? $.
simp22l $p |- ( ( ta /\ ( ch /\ ( ph /\ ps ) /\ th ) /\ et ) -> ph ) $= ? $.
simp22r $p |- ( ( ta /\ ( ch /\ ( ph /\ ps ) /\ th ) /\ et ) -> ps ) $= ? $.
simp23l $p |- ( ( ta /\ ( ch /\ th /\ ( ph /\ ps ) ) /\ et ) -> ph ) $= ? $.
simp23r $p |- ( ( ta /\ ( ch /\ th /\ ( ph /\ ps ) ) /\ et ) -> ps ) $= ? $.
simp31l $p |- ( ( ta /\ et /\ ( ( ph /\ ps ) /\ ch /\ th ) ) -> ph ) $= ? $.
simp31r $p |- ( ( ta /\ et /\ ( ( ph /\ ps ) /\ ch /\ th ) ) -> ps ) $= ? $.
simp32l $p |- ( ( ta /\ et /\ ( ch /\ ( ph /\ ps ) /\ th ) ) -> ph ) $= ? $.
simp32r $p |- ( ( ta /\ et /\ ( ch /\ ( ph /\ ps ) /\ th ) ) -> ps ) $= ? $.
simp33l $p |- ( ( ta /\ et /\ ( ch /\ th /\ ( ph /\ ps ) ) ) -> ph ) $= ? $.
simp33r $p |- ( ( ta /\ et /\ ( ch /\ th /\ ( ph /\ ps ) ) ) -> ps ) $= ? $.
simp111 $p |- ( ( ( ( ph /\ ps /\ ch ) /\ th /\ ta ) /\ et /\ ze ) -> ph ) $= ? $.
simp112 $p |- ( ( ( ( ph /\ ps /\ ch ) /\ th /\ ta ) /\ et /\ ze ) -> ps ) $= ? $.
simp113 $p |- ( ( ( ( ph /\ ps /\ ch ) /\ th /\ ta ) /\ et /\ ze ) -> ch ) $= ? $.
simp121 $p |- ( ( ( th /\ ( ph /\ ps /\ ch ) /\ ta ) /\ et /\ ze ) -> ph ) $= ? $.
simp122 $p |- ( ( ( th /\ ( ph /\ ps /\ ch ) /\ ta ) /\ et /\ ze ) -> ps ) $= ? $.
simp123 $p |- ( ( ( th /\ ( ph /\ ps /\ ch ) /\ ta ) /\ et /\ ze ) -> ch ) $= ? $.
simp131 $p |- ( ( ( th /\ ta /\ ( ph /\ ps /\ ch ) ) /\ et /\ ze ) -> ph ) $= ? $.
simp132 $p |- ( ( ( th /\ ta /\ ( ph /\ ps /\ ch ) ) /\ et /\ ze ) -> ps ) $= ? $.
simp133 $p |- ( ( ( th /\ ta /\ ( ph /\ ps /\ ch ) ) /\ et /\ ze ) -> ch ) $= ? $.
simp211 $p |- ( ( et /\ ( ( ph /\ ps /\ ch ) /\ th /\ ta ) /\ ze ) -> ph ) $= ? $.
simp212 $p |- ( ( et /\ ( ( ph /\ ps /\ ch ) /\ th /\ ta ) /\ ze ) -> ps ) $= ? $.
simp213 $p |- ( ( et /\ ( ( ph /\ ps /\ ch ) /\ th /\ ta ) /\ ze ) -> ch ) $= ? $.
simp221 $p |- ( ( et /\ ( th /\ ( ph /\ ps /\ ch ) /\ ta ) /\ ze ) -> ph ) $= ? $.
simp222 $p |- ( ( et /\ ( th /\ ( ph /\ ps /\ ch ) /\ ta ) /\ ze ) -> ps ) $= ? $.
simp223 $p |- ( ( et /\ ( th /\ ( ph /\ ps /\ ch ) /\ ta ) /\ ze ) -> ch ) $= ? $.
simp231 $p |- ( ( et /\ ( th /\ ta /\ ( ph /\ ps /\ ch ) ) /\ ze ) -> ph ) $= ? $.
simp232 $p |- ( ( et /\ ( th /\ ta /\ ( ph /\ ps /\ ch ) ) /\ ze ) -> ps ) $= ? $.
simp233 $p |- ( ( et /\ ( th /\ ta /\ ( ph /\ ps /\ ch ) ) /\ ze ) -> ch ) $= ? $.
simp311 $p |- ( ( et /\ ze /\ ( ( ph /\ ps /\ ch ) /\ th /\ ta ) ) -> ph ) $= ? $.
simp312 $p |- ( ( et /\ ze /\ ( ( ph /\ ps /\ ch ) /\ th /\ ta ) ) -> ps ) $= ? $.
simp313 $p |- ( ( et /\ ze /\ ( ( ph /\ ps /\ ch ) /\ th /\ ta ) ) -> ch ) $= ? $.
simp321 $p |- ( ( et /\ ze /\ ( th /\ ( ph /\ ps /\ ch ) /\ ta ) ) -> ph ) $= ? $.
simp322 $p |- ( ( et /\ ze /\ ( th /\ ( ph /\ ps /\ ch ) /\ ta ) ) -> ps ) $= ? $.
simp323 $p |- ( ( et /\ ze /\ ( th /\ ( ph /\ ps /\ ch ) /\ ta ) ) -> ch ) $= ? $.
simp331 $p |- ( ( et /\ ze /\ ( th /\ ta /\ ( ph /\ ps /\ ch ) ) ) -> ph ) $= ? $.
simp332 $p |- ( ( et /\ ze /\ ( th /\ ta /\ ( ph /\ ps /\ ch ) ) ) -> ps ) $= ? $.
simp333 $p |- ( ( et /\ ze /\ ( th /\ ta /\ ( ph /\ ps /\ ch ) ) ) -> ch ) $= ? $.
3mix1 $p |- ( ph -> ( ph \/ ps \/ ch ) ) $= ? $.
3mix2 $p |- ( ph -> ( ps \/ ph \/ ch ) ) $= ? $.
3mix3 $p |- ( ph -> ( ps \/ ch \/ ph ) ) $= ? $.
pm3.2an3 $p |- ( ph -> ( ps -> ( ch -> ( ph /\ ps /\ ch ) ) ) ) $= ? $.
3impexp $p |- ( ( ( ph /\ ps /\ ch ) -> th ) <-> ( ph -> ( ps -> ( ch -> th ) ) ) ) $= ? $.
4anpull2 $p |- ( ( ( ph /\ ps ) /\ ( ch /\ th ) ) <-> ( ( ph /\ ch /\ th ) /\ ps ) ) $= ? $.
3jao $p |- ( ( ( ph -> ps ) /\ ( ch -> ps ) /\ ( th -> ps ) ) -> ( ( ph \/ ch \/ th ) -> ps ) ) $= ? $.
3jaob $p |- ( ( ( ph \/ ch \/ th ) -> ps ) <-> ( ( ph -> ps ) /\ ( ch -> ps ) /\ ( th -> ps ) ) ) $= ? $.
an6 $p |- ( ( ( ph /\ ps /\ ch ) /\ ( th /\ ta /\ et ) ) <-> ( ( ph /\ th ) /\ ( ps /\ ta ) /\ ( ch /\ et ) ) ) $= ? $.
3an6 $p |- ( ( ( ph /\ ps ) /\ ( ch /\ th ) /\ ( ta /\ et ) ) <-> ( ( ph /\ ch /\ ta ) /\ ( ps /\ th /\ et ) ) ) $= ? $.
3or6 $p |- ( ( ( ph \/ ps ) \/ ( ch \/ th ) \/ ( ta \/ et ) ) <-> ( ( ph \/ ch \/ ta ) \/ ( ps \/ th \/ et ) ) ) $= ? $.
an3andi $p |- ( ( ph /\ ( ps /\ ch /\ th ) ) <-> ( ( ph /\ ps ) /\ ( ph /\ ch ) /\ ( ph /\ th ) ) ) $= ? $.
an33rean $p |- ( ( ( ph /\ ps /\ ch ) /\ ( th /\ ta /\ et ) /\ ( ze /\ si /\ rh ) ) <-> ( ( ph /\ ta /\ rh ) /\ ( ( ps /\ th ) /\ ( et /\ si ) /\ ( ch /\ ze ) ) ) ) $= ? $.
3orel2 $p |- ( -. ps -> ( ( ph \/ ps \/ ch ) -> ( ph \/ ch ) ) ) $= ? $.
3orel3 $p |- ( -. ch -> ( ( ph \/ ps \/ ch ) -> ( ph \/ ps ) ) ) $= ? $.
3orel13 $p |- ( ( -. ph /\ -. ch ) -> ( ( ph \/ ps \/ ch ) -> ps ) ) $= ? $.
$c -/\ $.
wnan $a wff ( ph -/\ ps ) $.
df-nan $a |- ( ( ph -/\ ps ) <-> -. ( ph /\ ps ) ) $.
nanan $p |- ( ( ph /\ ps ) <-> -. ( ph -/\ ps ) ) $= ? $.
dfnan2 $p |- ( ( ph -/\ ps ) <-> ( ph -> -. ps ) ) $= ? $.
nanor $p |- ( ( ph -/\ ps ) <-> ( -. ph \/ -. ps ) ) $= ? $.
nancom $p |- ( ( ph -/\ ps ) <-> ( ps -/\ ph ) ) $= ? $.
nannan $p |- ( ( ph -/\ ( ps -/\ ch ) ) <-> ( ph -> ( ps /\ ch ) ) ) $= ? $.
nanim $p |- ( ( ph -> ps ) <-> ( ph -/\ ( ps -/\ ps ) ) ) $= ? $.
nannot $p |- ( -. ph <-> ( ph -/\ ph ) ) $= ? $.
nanbi $p |- ( ( ph <-> ps ) <-> ( ( ph -/\ ps ) -/\ ( ( ph -/\ ph ) -/\ ( ps -/\ ps ) ) ) ) $= ? $.
nanbi1 $p |- ( ( ph <-> ps ) -> ( ( ph -/\ ch ) <-> ( ps -/\ ch ) ) ) $= ? $.
nanbi2 $p |- ( ( ph <-> ps ) -> ( ( ch -/\ ph ) <-> ( ch -/\ ps ) ) ) $= ? $.
nanbi12 $p |- ( ( ( ph <-> ps ) /\ ( ch <-> th ) ) -> ( ( ph -/\ ch ) <-> ( ps -/\ th ) ) ) $= ? $.
nanass $p |- ( ( ph <-> ch ) <-> ( ( ( ph -/\ ps ) -/\ ch ) <-> ( ph -/\ ( ps -/\ ch ) ) ) ) $= ? $.
$c \/_ $.
wxo $a wff ( ph \/_ ps ) $.
df-xor $a |- ( ( ph \/_ ps ) <-> -. ( ph <-> ps ) ) $.
xnor $p |- ( ( ph <-> ps ) <-> -. ( ph \/_ ps ) ) $= ? $.
xorcom $p |- ( ( ph \/_ ps ) <-> ( ps \/_ ph ) ) $= ? $.
xorass $p |- ( ( ( ph \/_ ps ) \/_ ch ) <-> ( ph \/_ ( ps \/_ ch ) ) ) $= ? $.
excxor $p |- ( ( ph \/_ ps ) <-> ( ( ph /\ -. ps ) \/ ( -. ph /\ ps ) ) ) $= ? $.
xor2 $p |- ( ( ph \/_ ps ) <-> ( ( ph \/ ps ) /\ -. ( ph /\ ps ) ) ) $= ? $.
xoror $p |- ( ( ph \/_ ps ) -> ( ph \/ ps ) ) $= ? $.
xornan $p |- ( ( ph \/_ ps ) -> -. ( ph /\ ps ) ) $= ? $.
xornan2 $p |- ( ( ph \/_ ps ) -> ( ph -/\ ps ) ) $= ? $.
xorneg2 $p |- ( ( ph \/_ -. ps ) <-> -. ( ph \/_ ps ) ) $= ? $.
xorneg1 $p |- ( ( -. ph \/_ ps ) <-> -. ( ph \/_ ps ) ) $= ? $.
xorneg $p |- ( ( -. ph \/_ -. ps ) <-> ( ph \/_ ps ) ) $= ? $.
anxordi $p |- ( ( ph /\ ( ps \/_ ch ) ) <-> ( ( ph /\ ps ) \/_ ( ph /\ ch ) ) ) $= ? $.
xorexmid $p |- ( ph \/_ -. ph ) $= ? $.
$c -\/ $.
wnor $a wff ( ph -\/ ps ) $.
df-nor $a |- ( ( ph -\/ ps ) <-> -. ( ph \/ ps ) ) $.
norcom $p |- ( ( ph -\/ ps ) <-> ( ps -\/ ph ) ) $= ? $.
nornot $p |- ( -. ph <-> ( ph -\/ ph ) ) $= ? $.
noran $p |- ( ( ph /\ ps ) <-> ( ( ph -\/ ph ) -\/ ( ps -\/ ps ) ) ) $= ? $.
noror $p |- ( ( ph \/ ps ) <-> ( ( ph -\/ ps ) -\/ ( ph -\/ ps ) ) ) $= ? $.
norasslem1 $p |- ( ( ( ph \/ ps ) -> ch ) <-> ( ( ph -\/ ps ) \/ ch ) ) $= ? $.
norasslem2 $p |- ( ph -> ( ps <-> ( ( ph \/ ch ) -> ps ) ) ) $= ? $.
norasslem3 $p |- ( -. ph -> ( ( ps -> ch ) <-> ( ( ph \/ ps ) -> ch ) ) ) $= ? $.
norass $p |- ( ( ph <-> ch ) <-> ( ( ( ph -\/ ps ) -\/ ch ) <-> ( ph -\/ ( ps -\/ ch ) ) ) ) $= ? $.
$c A. $.
$c setvar $.
$( $j syntax 'setvar'; bound 'setvar'; $)
${
$v x $.
vx.wal $f setvar x $.
wal $a wff A. x ph $.
$}
$c class $.
$( $j syntax 'class'; $)
${
$v x $.
vx.cv $f setvar x $.
cv $a class x $.
$}
$c = $.
${
$v A $.
$v B $.
cA.wceq $f class A $.
cB.wceq $f class B $.
wceq $a wff A = B $.
$}
$c T. $.
wtru $a wff T. $.
${
$v x $.
$v y $.
vx.tru $f setvar x $.
vy.tru $f setvar y $.
trujust $p |- ( ( A. x x = x -> A. x x = x ) <-> ( A. y y = y -> A. y y = y ) ) $= ? $.
df-tru $a |- ( T. <-> ( A. x x = x -> A. x x = x ) ) $.
tru $p |- T. $= ? $.
$}
dftru2 $p |- ( T. <-> ( ph -> ph ) ) $= ? $.
trut $p |- ( ph <-> ( T. -> ph ) ) $= ? $.
tbtru $p |- ( ph <-> ( ph <-> T. ) ) $= ? $.
trud $p |- ( ph -> T. ) $= ? $.
truan $p |- ( ( T. /\ ph ) <-> ph ) $= ? $.
$c F. $.
wfal $a wff F. $.
df-fal $a |- ( F. <-> -. T. ) $.
fal $p |- -. F. $= ? $.
nbfal $p |- ( -. ph <-> ( ph <-> F. ) ) $= ? $.
falim $p |- ( F. -> ph ) $= ? $.
falimd $p |- ( ( ph /\ F. ) -> ps ) $= ? $.
dfnot $p |- ( -. ph <-> ( ph -> F. ) ) $= ? $.
truimtru $p |- ( ( T. -> T. ) <-> T. ) $= ? $.
truimfal $p |- ( ( T. -> F. ) <-> F. ) $= ? $.
falimtru $p |- ( ( F. -> T. ) <-> T. ) $= ? $.
falimfal $p |- ( ( F. -> F. ) <-> T. ) $= ? $.
nottru $p |- ( -. T. <-> F. ) $= ? $.
notfal $p |- ( -. F. <-> T. ) $= ? $.
trubitru $p |- ( ( T. <-> T. ) <-> T. ) $= ? $.
falbitru $p |- ( ( F. <-> T. ) <-> F. ) $= ? $.
trubifal $p |- ( ( T. <-> F. ) <-> F. ) $= ? $.
falbifal $p |- ( ( F. <-> F. ) <-> T. ) $= ? $.
truantru $p |- ( ( T. /\ T. ) <-> T. ) $= ? $.
truanfal $p |- ( ( T. /\ F. ) <-> F. ) $= ? $.
falantru $p |- ( ( F. /\ T. ) <-> F. ) $= ? $.
falanfal $p |- ( ( F. /\ F. ) <-> F. ) $= ? $.
truortru $p |- ( ( T. \/ T. ) <-> T. ) $= ? $.
truorfal $p |- ( ( T. \/ F. ) <-> T. ) $= ? $.
falortru $p |- ( ( F. \/ T. ) <-> T. ) $= ? $.
falorfal $p |- ( ( F. \/ F. ) <-> F. ) $= ? $.
trunantru $p |- ( ( T. -/\ T. ) <-> F. ) $= ? $.
trunanfal $p |- ( ( T. -/\ F. ) <-> T. ) $= ? $.
falnantru $p |- ( ( F. -/\ T. ) <-> T. ) $= ? $.
falnanfal $p |- ( ( F. -/\ F. ) <-> T. ) $= ? $.
truxortru $p |- ( ( T. \/_ T. ) <-> F. ) $= ? $.
truxorfal $p |- ( ( T. \/_ F. ) <-> T. ) $= ? $.
falxortru $p |- ( ( F. \/_ T. ) <-> T. ) $= ? $.
falxorfal $p |- ( ( F. \/_ F. ) <-> F. ) $= ? $.
trunortru $p |- ( ( T. -\/ T. ) <-> F. ) $= ? $.
trunorfal $p |- ( ( T. -\/ F. ) <-> F. ) $= ? $.
falnortru $p |- ( ( F. -\/ T. ) <-> F. ) $= ? $.
falnorfal $p |- ( ( F. -\/ F. ) <-> T. ) $= ? $.
$c hadd $.
whad $a wff hadd ( ph , ps , ch ) $.
df-had $a |- ( hadd ( ph , ps , ch ) <-> ( ( ph \/_ ps ) \/_ ch ) ) $.
hadass $p |- ( hadd ( ph , ps , ch ) <-> ( ph \/_ ( ps \/_ ch ) ) ) $= ? $.
hadbi $p |- ( hadd ( ph , ps , ch ) <-> ( ( ph <-> ps ) <-> ch ) ) $= ? $.
hadcoma $p |- ( hadd ( ph , ps , ch ) <-> hadd ( ps , ph , ch ) ) $= ? $.
hadcomb $p |- ( hadd ( ph , ps , ch ) <-> hadd ( ph , ch , ps ) ) $= ? $.
hadrot $p |- ( hadd ( ph , ps , ch ) <-> hadd ( ps , ch , ph ) ) $= ? $.
hadnot $p |- ( -. hadd ( ph , ps , ch ) <-> hadd ( -. ph , -. ps , -. ch ) ) $= ? $.
had1 $p |- ( ph <-> ( hadd ( ph , ps , ch ) <-> ( ps <-> ch ) ) ) $= ? $.
had0 $p |- ( -. ph <-> ( hadd ( ph , ps , ch ) <-> ( ps \/_ ch ) ) ) $= ? $.
hadifp $p |- ( hadd ( ph , ps , ch ) <-> if- ( ph , ( ps <-> ch ) , ( ps \/_ ch ) ) ) $= ? $.
$c cadd $.
wcad $a wff cadd ( ph , ps , ch ) $.
df-cad $a |- ( cadd ( ph , ps , ch ) <-> ( ( ph /\ ps ) \/ ( ch /\ ( ph \/_ ps ) ) ) ) $.
cador $p |- ( cadd ( ph , ps , ch ) <-> ( ( ph /\ ps ) \/ ( ph /\ ch ) \/ ( ps /\ ch ) ) ) $= ? $.
cadan $p |- ( cadd ( ph , ps , ch ) <-> ( ( ph \/ ps ) /\ ( ph \/ ch ) /\ ( ps \/ ch ) ) ) $= ? $.
cadcoma $p |- ( cadd ( ph , ps , ch ) <-> cadd ( ps , ph , ch ) ) $= ? $.
cadcomb $p |- ( cadd ( ph , ps , ch ) <-> cadd ( ph , ch , ps ) ) $= ? $.
cadrot $p |- ( cadd ( ph , ps , ch ) <-> cadd ( ps , ch , ph ) ) $= ? $.
cadnot $p |- ( -. cadd ( ph , ps , ch ) <-> cadd ( -. ph , -. ps , -. ch ) ) $= ? $.
cad11 $p |- ( ( ph /\ ps ) -> cadd ( ph , ps , ch ) ) $= ? $.
cad1 $p |- ( ch -> ( cadd ( ph , ps , ch ) <-> ( ph \/ ps ) ) ) $= ? $.
cad0 $p |- ( -. ch -> ( cadd ( ph , ps , ch ) <-> ( ph /\ ps ) ) ) $= ? $.
cadifp $p |- ( cadd ( ph , ps , ch ) <-> if- ( ch , ( ph \/ ps ) , ( ph /\ ps ) ) ) $= ? $.
cadtru $p |- cadd ( T. , T. , ph ) $= ? $.
minimp $p |- ( ph -> ( ( ps -> ch ) -> ( ( ( th -> ps ) -> ( ch -> ta ) ) -> ( ps -> ta ) ) ) ) $= ? $.
minimp-syllsimp $p |- ( ( ( ph -> ps ) -> ch ) -> ( ps -> ch ) ) $= ? $.
minimp-ax1 $p |- ( ph -> ( ps -> ph ) ) $= ? $.
minimp-ax2c $p |- ( ( ph -> ps ) -> ( ( ph -> ( ps -> ch ) ) -> ( ph -> ch ) ) ) $= ? $.
minimp-ax2 $p |- ( ( ph -> ( ps -> ch ) ) -> ( ( ph -> ps ) -> ( ph -> ch ) ) ) $= ? $.
minimp-pm2.43 $p |- ( ( ph -> ( ph -> ps ) ) -> ( ph -> ps ) ) $= ? $.
impsingle $p |- ( ( ( ph -> ps ) -> ch ) -> ( ( ch -> ph ) -> ( th -> ph ) ) ) $= ? $.
impsingle-step4 $p |- ( ( ( ph -> ps ) -> ph ) -> ( ch -> ph ) ) $= ? $.
impsingle-step8 $p |- ( ( ( ph -> ps ) -> ch ) -> ( ps -> ch ) ) $= ? $.
impsingle-ax1 $p |- ( ph -> ( ps -> ph ) ) $= ? $.
impsingle-step15 $p |- ( ( ( ph -> ps ) -> ( ch -> th ) ) -> ( ( ph -> th ) -> ( ch -> th ) ) ) $= ? $.
impsingle-step18 $p |- ( ( ( ( ph -> ps ) -> ( ch -> ps ) ) -> ( ( ( ps -> th ) -> ph ) -> ta ) ) -> ( et -> ( ( ( ps -> th ) -> ph ) -> ta ) ) ) $= ? $.
impsingle-step19 $p |- ( ( ( ( ph -> ps ) -> ch ) -> ( th -> ps ) ) -> ( ( ( ps -> ch ) -> th ) -> ( ph -> ps ) ) ) $= ? $.
impsingle-step20 $p |- ( ( ( ( ph -> ps ) -> ps ) -> ( ch -> ps ) ) -> ( ( ( ps -> th ) -> ph ) -> ( ch -> ps ) ) ) $= ? $.
impsingle-step21 $p |- ( ( ( ( ph -> ps ) -> ch ) -> ch ) -> ( ( ch -> ps ) -> ( ph -> ps ) ) ) $= ? $.
impsingle-step22 $p |- ( ph -> ph ) $= ? $.
impsingle-step25 $p |- ( ( ph -> ps ) -> ( ( ( ph -> ch ) -> ps ) -> ps ) ) $= ? $.
impsingle-imim1 $p |- ( ( ph -> ps ) -> ( ( ps -> ch ) -> ( ph -> ch ) ) ) $= ? $.
impsingle-peirce $p |- ( ( ( ph -> ps ) -> ph ) -> ph ) $= ? $.
tarski-bernays-ax2 $p |- ( ( ph -> ( ps -> ch ) ) -> ( ( ph -> ps ) -> ( ph -> ch ) ) ) $= ? $.
meredith $p |- ( ( ( ( ( ph -> ps ) -> ( -. ch -> -. th ) ) -> ch ) -> ta ) -> ( ( ta -> ph ) -> ( th -> ph ) ) ) $= ? $.
merlem1 $p |- ( ( ( ch -> ( -. ph -> ps ) ) -> ta ) -> ( ph -> ta ) ) $= ? $.
merlem2 $p |- ( ( ( ph -> ph ) -> ch ) -> ( th -> ch ) ) $= ? $.
merlem3 $p |- ( ( ( ps -> ch ) -> ph ) -> ( ch -> ph ) ) $= ? $.
merlem4 $p |- ( ta -> ( ( ta -> ph ) -> ( th -> ph ) ) ) $= ? $.
merlem5 $p |- ( ( ph -> ps ) -> ( -. -. ph -> ps ) ) $= ? $.
merlem6 $p |- ( ch -> ( ( ( ps -> ch ) -> ph ) -> ( th -> ph ) ) ) $= ? $.
merlem7 $p |- ( ph -> ( ( ( ps -> ch ) -> th ) -> ( ( ( ch -> ta ) -> ( -. th -> -. ps ) ) -> th ) ) ) $= ? $.
merlem8 $p |- ( ( ( ps -> ch ) -> th ) -> ( ( ( ch -> ta ) -> ( -. th -> -. ps ) ) -> th ) ) $= ? $.
merlem9 $p |- ( ( ( ph -> ps ) -> ( ch -> ( th -> ( ps -> ta ) ) ) ) -> ( et -> ( ch -> ( th -> ( ps -> ta ) ) ) ) ) $= ? $.
merlem10 $p |- ( ( ph -> ( ph -> ps ) ) -> ( th -> ( ph -> ps ) ) ) $= ? $.
merlem11 $p |- ( ( ph -> ( ph -> ps ) ) -> ( ph -> ps ) ) $= ? $.
merlem12 $p |- ( ( ( th -> ( -. -. ch -> ch ) ) -> ph ) -> ph ) $= ? $.
merlem13 $p |- ( ( ph -> ps ) -> ( ( ( th -> ( -. -. ch -> ch ) ) -> -. -. ph ) -> ps ) ) $= ? $.
luk-1 $p |- ( ( ph -> ps ) -> ( ( ps -> ch ) -> ( ph -> ch ) ) ) $= ? $.
luk-2 $p |- ( ( -. ph -> ph ) -> ph ) $= ? $.
luk-3 $p |- ( ph -> ( -. ph -> ps ) ) $= ? $.
luklem2 $p |- ( ( ph -> -. ps ) -> ( ( ( ph -> ch ) -> th ) -> ( ps -> th ) ) ) $= ? $.
luklem3 $p |- ( ph -> ( ( ( -. ph -> ps ) -> ch ) -> ( th -> ch ) ) ) $= ? $.
luklem4 $p |- ( ( ( ( -. ph -> ph ) -> ph ) -> ps ) -> ps ) $= ? $.
luklem5 $p |- ( ph -> ( ps -> ph ) ) $= ? $.
luklem6 $p |- ( ( ph -> ( ph -> ps ) ) -> ( ph -> ps ) ) $= ? $.
luklem7 $p |- ( ( ph -> ( ps -> ch ) ) -> ( ps -> ( ph -> ch ) ) ) $= ? $.
luklem8 $p |- ( ( ph -> ps ) -> ( ( ch -> ph ) -> ( ch -> ps ) ) ) $= ? $.
ax1 $p |- ( ph -> ( ps -> ph ) ) $= ? $.
ax2 $p |- ( ( ph -> ( ps -> ch ) ) -> ( ( ph -> ps ) -> ( ph -> ch ) ) ) $= ? $.
ax3 $p |- ( ( -. ph -> -. ps ) -> ( ps -> ph ) ) $= ? $.
nic-dfim $p |- ( ( ( ph -/\ ( ps -/\ ps ) ) -/\ ( ph -> ps ) ) -/\ ( ( ( ph -/\ ( ps -/\ ps ) ) -/\ ( ph -/\ ( ps -/\ ps ) ) ) -/\ ( ( ph -> ps ) -/\ ( ph -> ps ) ) ) ) $= ? $.
nic-dfneg $p |- ( ( ( ph -/\ ph ) -/\ -. ph ) -/\ ( ( ( ph -/\ ph ) -/\ ( ph -/\ ph ) ) -/\ ( -. ph -/\ -. ph ) ) ) $= ? $.
nic-ax $p |- ( ( ph -/\ ( ch -/\ ps ) ) -/\ ( ( ta -/\ ( ta -/\ ta ) ) -/\ ( ( th -/\ ch ) -/\ ( ( ph -/\ th ) -/\ ( ph -/\ th ) ) ) ) ) $= ? $.
nic-idlem1 $p |- ( ( th -/\ ( ta -/\ ( ta -/\ ta ) ) ) -/\ ( ( ( ph -/\ ( ch -/\ ps ) ) -/\ th ) -/\ ( ( ph -/\ ( ch -/\ ps ) ) -/\ th ) ) ) $= ? $.
nic-id $p |- ( ta -/\ ( ta -/\ ta ) ) $= ? $.
nic-swap $p |- ( ( th -/\ ph ) -/\ ( ( ph -/\ th ) -/\ ( ph -/\ th ) ) ) $= ? $.
nic-bijust $p |- ( ( ta -/\ ta ) -/\ ( ( ta -/\ ta ) -/\ ( ta -/\ ta ) ) ) $= ? $.
nic-luk1 $p |- ( ( ph -> ps ) -> ( ( ps -> ch ) -> ( ph -> ch ) ) ) $= ? $.
nic-luk2 $p |- ( ( -. ph -> ph ) -> ph ) $= ? $.
nic-luk3 $p |- ( ph -> ( -. ph -> ps ) ) $= ? $.
lukshef-ax1 $p |- ( ( ph -/\ ( ch -/\ ps ) ) -/\ ( ( th -/\ ( th -/\ th ) ) -/\ ( ( th -/\ ch ) -/\ ( ( ph -/\ th ) -/\ ( ph -/\ th ) ) ) ) ) $= ? $.
lukshefth1 $p |- ( ( ( ( ta -/\ ps ) -/\ ( ( ph -/\ ta ) -/\ ( ph -/\ ta ) ) ) -/\ ( th -/\ ( th -/\ th ) ) ) -/\ ( ph -/\ ( ps -/\ ch ) ) ) $= ? $.
lukshefth2 $p |- ( ( ta -/\ th ) -/\ ( ( th -/\ ta ) -/\ ( th -/\ ta ) ) ) $= ? $.
renicax $p |- ( ( ph -/\ ( ch -/\ ps ) ) -/\ ( ( ta -/\ ( ta -/\ ta ) ) -/\ ( ( th -/\ ch ) -/\ ( ( ph -/\ th ) -/\ ( ph -/\ th ) ) ) ) ) $= ? $.
tbw-bijust $p |- ( ( ph <-> ps ) <-> ( ( ( ph -> ps ) -> ( ( ps -> ph ) -> F. ) ) -> F. ) ) $= ? $.
tbw-negdf $p |- ( ( ( -. ph -> ( ph -> F. ) ) -> ( ( ( ph -> F. ) -> -. ph ) -> F. ) ) -> F. ) $= ? $.
tbw-ax1 $p |- ( ( ph -> ps ) -> ( ( ps -> ch ) -> ( ph -> ch ) ) ) $= ? $.
tbw-ax2 $p |- ( ph -> ( ps -> ph ) ) $= ? $.
tbw-ax3 $p |- ( ( ( ph -> ps ) -> ph ) -> ph ) $= ? $.
tbw-ax4 $p |- ( F. -> ph ) $= ? $.
tbwlem1 $p |- ( ( ph -> ( ps -> ch ) ) -> ( ps -> ( ph -> ch ) ) ) $= ? $.
tbwlem2 $p |- ( ( ph -> ( ps -> F. ) ) -> ( ( ( ph -> ch ) -> th ) -> ( ps -> th ) ) ) $= ? $.
tbwlem3 $p |- ( ( ( ( ( ph -> F. ) -> ph ) -> ph ) -> ps ) -> ps ) $= ? $.
tbwlem4 $p |- ( ( ( ph -> F. ) -> ps ) -> ( ( ps -> F. ) -> ph ) ) $= ? $.
tbwlem5 $p |- ( ( ( ph -> ( ps -> F. ) ) -> F. ) -> ph ) $= ? $.
re1luk1 $p |- ( ( ph -> ps ) -> ( ( ps -> ch ) -> ( ph -> ch ) ) ) $= ? $.
re1luk2 $p |- ( ( -. ph -> ph ) -> ph ) $= ? $.
re1luk3 $p |- ( ph -> ( -. ph -> ps ) ) $= ? $.
merco1 $p |- ( ( ( ( ( ph -> ps ) -> ( ch -> F. ) ) -> th ) -> ta ) -> ( ( ta -> ph ) -> ( ch -> ph ) ) ) $= ? $.
merco1lem1 $p |- ( ph -> ( F. -> ch ) ) $= ? $.
retbwax4 $p |- ( F. -> ph ) $= ? $.
retbwax2 $p |- ( ph -> ( ps -> ph ) ) $= ? $.
merco1lem2 $p |- ( ( ( ph -> ps ) -> ch ) -> ( ( ( ps -> ta ) -> ( ph -> F. ) ) -> ch ) ) $= ? $.
merco1lem3 $p |- ( ( ( ph -> ps ) -> ( ch -> F. ) ) -> ( ch -> ph ) ) $= ? $.
merco1lem4 $p |- ( ( ( ph -> ps ) -> ch ) -> ( ps -> ch ) ) $= ? $.
merco1lem5 $p |- ( ( ( ( ph -> F. ) -> ch ) -> ta ) -> ( ph -> ta ) ) $= ? $.
merco1lem6 $p |- ( ( ph -> ( ph -> ps ) ) -> ( ch -> ( ph -> ps ) ) ) $= ? $.
merco1lem7 $p |- ( ph -> ( ( ( ps -> ch ) -> ps ) -> ps ) ) $= ? $.
retbwax3 $p |- ( ( ( ph -> ps ) -> ph ) -> ph ) $= ? $.
merco1lem8 $p |- ( ph -> ( ( ps -> ( ps -> ch ) ) -> ( ps -> ch ) ) ) $= ? $.
merco1lem9 $p |- ( ( ph -> ( ph -> ps ) ) -> ( ph -> ps ) ) $= ? $.
merco1lem10 $p |- ( ( ( ( ( ph -> ps ) -> ch ) -> ( ta -> ch ) ) -> ph ) -> ( th -> ph ) ) $= ? $.
merco1lem11 $p |- ( ( ph -> ps ) -> ( ( ( ch -> ( ph -> ta ) ) -> F. ) -> ps ) ) $= ? $.
merco1lem12 $p |- ( ( ph -> ps ) -> ( ( ( ch -> ( ph -> ta ) ) -> ph ) -> ps ) ) $= ? $.
merco1lem13 $p |- ( ( ( ( ph -> ps ) -> ( ch -> ps ) ) -> ta ) -> ( ph -> ta ) ) $= ? $.
merco1lem14 $p |- ( ( ( ( ph -> ps ) -> ps ) -> ch ) -> ( ph -> ch ) ) $= ? $.
merco1lem15 $p |- ( ( ph -> ps ) -> ( ph -> ( ch -> ps ) ) ) $= ? $.
merco1lem16 $p |- ( ( ( ph -> ( ps -> ch ) ) -> ta ) -> ( ( ph -> ch ) -> ta ) ) $= ? $.
merco1lem17 $p |- ( ( ( ( ( ph -> ps ) -> ph ) -> ch ) -> ta ) -> ( ( ph -> ch ) -> ta ) ) $= ? $.
merco1lem18 $p |- ( ( ph -> ( ps -> ch ) ) -> ( ( ps -> ph ) -> ( ps -> ch ) ) ) $= ? $.
retbwax1 $p |- ( ( ph -> ps ) -> ( ( ps -> ch ) -> ( ph -> ch ) ) ) $= ? $.
merco2 $p |- ( ( ( ph -> ps ) -> ( ( F. -> ch ) -> th ) ) -> ( ( th -> ph ) -> ( ta -> ( et -> ph ) ) ) ) $= ? $.
mercolem1 $p |- ( ( ( ph -> ps ) -> ch ) -> ( ps -> ( th -> ch ) ) ) $= ? $.
mercolem2 $p |- ( ( ( ph -> ps ) -> ph ) -> ( ch -> ( th -> ph ) ) ) $= ? $.
mercolem3 $p |- ( ( ps -> ch ) -> ( ps -> ( ph -> ch ) ) ) $= ? $.
mercolem4 $p |- ( ( th -> ( et -> ph ) ) -> ( ( ( th -> ch ) -> ph ) -> ( ta -> ( et -> ph ) ) ) ) $= ? $.
mercolem5 $p |- ( th -> ( ( th -> ph ) -> ( ta -> ( ch -> ph ) ) ) ) $= ? $.
mercolem6 $p |- ( ( ph -> ( ps -> ( ph -> ch ) ) ) -> ( ps -> ( ph -> ch ) ) ) $= ? $.
mercolem7 $p |- ( ( ph -> ps ) -> ( ( ( ph -> ch ) -> ( th -> ps ) ) -> ( th -> ps ) ) ) $= ? $.
mercolem8 $p |- ( ( ph -> ps ) -> ( ( ps -> ( ph -> ch ) ) -> ( ta -> ( th -> ( ph -> ch ) ) ) ) ) $= ? $.
re1tbw1 $p |- ( ( ph -> ps ) -> ( ( ps -> ch ) -> ( ph -> ch ) ) ) $= ? $.
re1tbw2 $p |- ( ph -> ( ps -> ph ) ) $= ? $.
re1tbw3 $p |- ( ( ( ph -> ps ) -> ph ) -> ph ) $= ? $.
re1tbw4 $p |- ( F. -> ph ) $= ? $.
rb-bijust $p |- ( ( ph <-> ps ) <-> -. ( -. ( -. ph \/ ps ) \/ -. ( -. ps \/ ph ) ) ) $= ? $.
rb-imdf $p |- -. ( -. ( -. ( ph -> ps ) \/ ( -. ph \/ ps ) ) \/ -. ( -. ( -. ph \/ ps ) \/ ( ph -> ps ) ) ) $= ? $.
rb-ax1 $p |- ( -. ( -. ps \/ ch ) \/ ( -. ( ph \/ ps ) \/ ( ph \/ ch ) ) ) $= ? $.
rb-ax2 $p |- ( -. ( ph \/ ps ) \/ ( ps \/ ph ) ) $= ? $.
rb-ax3 $p |- ( -. ph \/ ( ps \/ ph ) ) $= ? $.
rb-ax4 $p |- ( -. ( ph \/ ph ) \/ ph ) $= ? $.
rblem2 $p |- ( -. ( ch \/ ph ) \/ ( ch \/ ( ph \/ ps ) ) ) $= ? $.
rblem3 $p |- ( -. ( ch \/ ph ) \/ ( ( ch \/ ps ) \/ ph ) ) $= ? $.
rblem5 $p |- ( -. ( -. -. ph \/ ps ) \/ ( -. -. ps \/ ph ) ) $= ? $.
re2luk1 $p |- ( ( ph -> ps ) -> ( ( ps -> ch ) -> ( ph -> ch ) ) ) $= ? $.
re2luk2 $p |- ( ( -. ph -> ph ) -> ph ) $= ? $.
re2luk3 $p |- ( ph -> ( -. ph -> ps ) ) $= ? $.
$v x $.
$v y $.
vx $f setvar x $.
vy $f setvar y $.
$v A $.
$v B $.
$v R $.
cA $f class A $.
cB $f class B $.
cR $f class R $.
$v F $.
cF $f class F $.
wbr $a wff A R B $.
co $a class ( A F B ) $.
$( $j type_conversions; $)
w-bnj17 $a wff ( ph /\ ps /\ ch /\ th ) $.
w3nand $a wff ( ph -/\ ps -/\ ch ) $.
