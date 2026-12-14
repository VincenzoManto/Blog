# Quaderno di lavoro: 2^n in base 3 senza cifra 2

## Stato letteratura (ricerca web, da verificare sulle fonti)
- Lagarias, "Ternary expansions of powers of 2", arXiv math/0512006 (J. London Math. Soc. 2009):
  versione reale con dimensione di Hausdorff log_3 2; congettura E sui pattern; analogia con Furstenberg.
- Saye 2022 (arXiv 2202.13256, J. Integer Seq.): verifica fino a n <= 2*3^45 ~ 5.9e21
  con costruzione ricorsiva delle cifre finali.
- Dimitrov-Howe, arXiv 2105.06440: potenze di 3 con pochi bit non nulli (problema collegato di Erdos).
- Il problema risulta ancora aperto.

## Osservazioni numeriche (n <= 20000, script nello scratchpad)
- Uniche potenze senza cifra 2: n = 0, 2, 8.
- Per ogni 9 <= n <= 20000 compare un 2 entro le prime 12 cifre da UNO dei due estremi.
  Caso peggiore: n = 11510, dove il primo 2 e' alla posizione 10 (dall'estremo piu' vicino).
- Prefisso piu' lungo senza 2: dal basso 21 cifre (n=1134), dall'alto 22 cifre (n=1690),
  coerente con ~log_{3/2} n (statistica "casuale").

## Idea per Fase 3
Se per ogni n >= 9 un 2 compare sempre entro K(n) cifre da un estremo con K(n) = O(log n),
la congettura segue. I dati suggeriscono K ~ 10-12 per n<=2e4. Capire se K(n) cresce
come log n (tipico, non basta a dimostrare nulla) o resta limitato (sarebbe un fatto forte e falsificabile).

## Stato formalizzazione (compila, tranne il teorema principale con sorry)
- noTwo_iff, periodicita' di 2^n mod 3^k, n dispari => cifra 2, riduzione a repunit R_s=(4^s-1)/3,
  exact_val / order_four (ordine di 4 mod 3^(m+1) = 3^m), R_inj, count_bound:
  #{s<N : R_s senza cifra 2} <= 2^m (N/3^m + 1)  (=> O(N^0.63)).

## Perche' il metodo si ferma qui (analisi)
- Il bound sfrutta s -> R_s mod 3^m solo su blocchi di 3^m esponenti consecutivi (m ~ log_3 N).
- Per controllare piu' cifre (m >> log N) bisognerebbe mostrare che il segmento s<N dell'orbita di 4 mod 3^m,
  lungo N ~ m (logaritmico nel modulo q=3^m), non si concentra nell'insieme di Cantor.
  Le stime di somme esponenziali note (Korobov, Bourgain-Glibichuk-Konyagin, Bourgain-Chang) richiedono segmenti/sottogruppi
  di taglia >= q^delta: lontanissimo da log q. Questo e' esattamente il buco aperto.
- La congettura E di Lagarias (ogni pattern finito compare in 2^n per n grande), applicata al pattern "2",
  e' la congettura stessa: nessuna via condizionale non circolare.
